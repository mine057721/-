// 선분 성장 규칙 (연속 버전, 기호적 섭동)
//
// 규칙
//  - 길이 2짜리 선분을 하나씩 더한다. 시작: 십자(기본) 또는 START=m 이면 180/m도 간격 선분 m개
//  - 팔 = 각 선분에서 가장 바깥 교점보다 바깥에 있는 끝 조각 (교차 없으면 선분 전체)
//  - 점수 = 새 선분(길이 2)이 가로지르는 서로 다른 선분의 팔 개수
//  - 매 단계 평면 전체의 최고점을 찾고, 최고점을 내는 영역(가로지르는 팔 조합)마다 하나씩 긋는다
//  - 영역 안에서는 (1) 가로지르는 팔들과의 최소 각이 최대인 방향 (2) 평행 이동 폭의 한가운데
//  - 선분 중심 = 첫 교점과 마지막 교점의 중점 (양 끝이 똑같이 남게)
//  - 기존 끝점을 지나는 경계 위치는 무한소 이동/회전(기호적 섭동)으로 판정 -> 결과가 기기와 무관하게 하나로 정해짐
//
// 컴파일:  gcc -O3 -fopenmp -ffp-contract=off -o seg seg_rule.c -lm      (스레드 수: -DNT=32 등)
//          (안드로이드 Termux: clang -O3 -fopenmp -static-openmp -ffp-contract=off -o seg seg_rule.c -lm)
// 실행:    ./seg 목표단계 시간제한초 캐시끔(0/1)        예) ./seg 1000 1e9 0
//          매 단계 segs.txt(선분 전체) 와 log.txt(단계 기록)를 저장, 다시 실행하면 이어서 계산
// 환경변수: START=6 SYMM=12   (30도 간격 6개 시작, 12방향 대칭 강제)   /   NOWEDGE=1 (대칭 강제 끔)
// log.txt 열: 단계 추가수 최고점 전체선분수 누적초 이번단계초 다시계산칸 기준점수
//
// seg5: same rule as seg3sym2B (D4-symmetric, wedge bases, no 25deg rule), plus
//  - dirty-region cache: results per base cell are reused unless something within L changed
//  - strip query for arms (only cells along the candidate line)
//  - each line evaluated once (only lines based at the base point i)
//  - deterministic order
// usage: seg5 steps timelimit [full]   (full=1 disables the cache, for verification)
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <math.h>
#include <stdint.h>
#include <omp.h>
#define L 2.0
#define EPS 1e-9
#ifndef NT
#define NT 8
#endif
typedef struct{double x1,y1,x2,y2;} Seg;
static Seg *S; static int nS=0, capS=0;
typedef struct{double px,py,dx,dy; int s,r;} Pert;   // symbolic perturbation of the line a segment was drawn on
static Pert *P;
static void addSeg(double a,double b,double c,double d){ if(nS==capS){capS=capS?capS*2:1024;S=realloc(S,capS*sizeof(Seg));P=realloc(P,capS*sizeof(Pert));} P[nS]=(Pert){0,0,0,0,0,0}; S[nS++]=(Seg){a,b,c,d}; }
// identical-segment test (images of one segment under the group agree to ~1e-15; distinct segments can be much closer than 1e-3)
#ifndef DUPTOL
#define DUPTOL 1e-8
#endif
#ifndef TOL
#define TOL 1e-9
#endif
static inline int sgnE(double x0,double x1){ if(fabs(x0)>TOL) return x0>0?1:-1; if(fabs(x1)>1e-12) return x1>0?1:-1; return 0; }
// does the perturbed line of segment y cross segment X strictly?
static int pertCross(int y,double ax,double ay,double bx,double by){ Pert*q=&P[y]; if(q->s==0&&q->r==0) return 0;
  double nx=-q->dy, ny=q->dx; double a0=nx*(ax-q->px)+ny*(ay-q->py), b0=nx*(bx-q->px)+ny*(by-q->py);
  double a1=-q->s-q->r*(q->dx*(ax-q->px)+q->dy*(ay-q->py)), b1=-q->s-q->r*(q->dx*(bx-q->px)+q->dy*(by-q->py));
  return sgnE(a0,a1)*sgnE(b0,b1)<0; }
typedef struct{ double cell; int *head,*next; int nx,ny; double ox,oy; } Grid;
static void gridBuild(Grid*g,double cell,int n,double*xs,double*ys){
  double mnx=1e18,mny=1e18,mxx=-1e18,mxy=-1e18; for(int i=0;i<n;i++){if(xs[i]<mnx)mnx=xs[i];if(ys[i]<mny)mny=ys[i];if(xs[i]>mxx)mxx=xs[i];if(ys[i]>mxy)mxy=ys[i];}
  g->cell=cell; g->ox=mnx-cell; g->oy=mny-cell; g->nx=(int)((mxx-mnx)/cell)+3; g->ny=(int)((mxy-mny)/cell)+3;
  g->head=realloc(g->head,sizeof(int)*g->nx*g->ny); for(int i=0;i<g->nx*g->ny;i++)g->head[i]=-1; g->next=realloc(g->next,sizeof(int)*(n>0?n:1));
  for(int i=n-1;i>=0;i--){int cx=(int)((xs[i]-g->ox)/cell),cy=(int)((ys[i]-g->oy)/cell); int c=cy*g->nx+cx; g->next[i]=g->head[c]; g->head[c]=i;}
}
#define GRID_FOR(g,px,py,rad,it) { int _c0=(int)(((px)-(rad)-(g)->ox)/(g)->cell),_c1=(int)(((px)+(rad)-(g)->ox)/(g)->cell),_r0=(int)(((py)-(rad)-(g)->oy)/(g)->cell),_r1=(int)(((py)+(rad)-(g)->oy)/(g)->cell); \
  if(_c0<0)_c0=0; if(_r0<0)_r0=0; if(_c1>=(g)->nx)_c1=(g)->nx-1; if(_r1>=(g)->ny)_r1=(g)->ny-1; \
  for(int _r=_r0;_r<=_r1;_r++) for(int _c=_c0;_c<=_c1;_c++) for(int it=(g)->head[_r*(g)->nx+_c]; it>=0; it=(g)->next[it])
#define GRID_END }
static int cmpInt(const void*a,const void*b){ return *(int*)a-*(int*)b; }
#define cmpInt0 cmpInt
static int segx(double px,double py,double rx,double ry,double qx,double qy,double sx,double sy,double*t,double*u){
  double d=rx*sy-ry*sx; if(fabs(d)<1e-12) return 0; double ax=qx-px, ay=qy-py; *t=(ax*sy-ay*sx)/d; *u=(ax*ry-ay*rx)/d; return 1; }

// ---- fixed cell grid (for arm strip queries and base-cell cache) ----
#define CS 0.5
#define GOFF 100.0
#define GN 400
static inline int cid(double x,double y){ int cx=(int)floor((x+GOFF)/CS), cy=(int)floor((y+GOFF)/CS); if(cx<0)cx=0; if(cy<0)cy=0; if(cx>=GN)cx=GN-1; if(cy>=GN)cy=GN-1; return cy*GN+cx; }

// ---- arms ----
static double *ax1,*ay1,*ax2,*ay2; static int *aown,*aid; static int nA=0,capA=0;
static double *tmn,*tmx,*ptmn,*ptmx; static int capT=0, prevNS=0;
static Grid gS={0},gE={0};
static double *smx,*smy; static int capSM=0;
static int *acStart,*acList; static int acCap=0; // CSR arms per fixed cell
static void buildArms(){
  if(nS>capSM){capSM=nS*2; smx=realloc(smx,8*capSM); smy=realloc(smy,8*capSM);}
  if(nS>capT){capT=nS*2; tmn=realloc(tmn,8*capT);tmx=realloc(tmx,8*capT);ptmn=realloc(ptmn,8*capT);ptmx=realloc(ptmx,8*capT);}
  for(int i=0;i<nS;i++){smx[i]=(S[i].x1+S[i].x2)/2; smy[i]=(S[i].y1+S[i].y2)/2;}
  gridBuild(&gS,L,nS,smx,smy);
  int need=2*nS+2; if(need>capA){capA=need*2; ax1=realloc(ax1,8*capA);ay1=realloc(ay1,8*capA);ax2=realloc(ax2,8*capA);ay2=realloc(ay2,8*capA);aown=realloc(aown,4*capA);aid=realloc(aid,4*capA);}
  #pragma omp parallel for num_threads(NT) schedule(dynamic,256)
  for(int i=0;i<nS;i++){
    double rx=S[i].x2-S[i].x1, ry=S[i].y2-S[i].y1, a=2, b=-1;
    GRID_FOR(&gS,smx[i],smy[i],L,j){ if(j==i) continue; double t,u;
      if(!segx(S[i].x1,S[i].y1,rx,ry,S[j].x1,S[j].y1,S[j].x2-S[j].x1,S[j].y2-S[j].y1,&t,&u)) continue;
      int it=(t>TOL&&t<1-TOL), iu=(u>TOL&&u<1-TOL), tu=(fabs(u)<=TOL||fabs(u-1)<=TOL), tt=(fabs(t)<=TOL||fabs(t-1)<=TOL), ok=0;
      if(it&&iu) ok=1;
      else if(it&&tu) ok=pertCross(i,S[j].x1,S[j].y1,S[j].x2,S[j].y2);      // j's tip lies on i: i's line was drawn through it
      else if(iu&&tt){ ok=pertCross(j,S[i].x1,S[i].y1,S[i].x2,S[i].y2); if(t<0)t=0; if(t>1)t=1; } // i's tip lies on j
      if(ok){ if(t<a)a=t; if(t>b)b=t; } } GRID_END
    tmn[i]=a; tmx[i]=b;
  }
  nA=0;
  for(int i=0;i<nS;i++){
    double rx=S[i].x2-S[i].x1, ry=S[i].y2-S[i].y1;
    if(tmx[i]<0){ ax1[nA]=S[i].x1;ay1[nA]=S[i].y1;ax2[nA]=S[i].x2;ay2[nA]=S[i].y2;aown[nA]=i;aid[nA++]=3*i+2; }
    else { ax1[nA]=S[i].x1;ay1[nA]=S[i].y1;ax2[nA]=S[i].x1+rx*tmn[i];ay2[nA]=S[i].y1+ry*tmn[i];aown[nA]=i;aid[nA++]=3*i;
           ax1[nA]=S[i].x1+rx*tmx[i];ay1[nA]=S[i].y1+ry*tmx[i];ax2[nA]=S[i].x2;ay2[nA]=S[i].y2;aown[nA]=i;aid[nA++]=3*i+1; }
  }
  // CSR of arms per fixed cell (by bbox)
  static int *cnt=0; if(!cnt) cnt=calloc(GN*GN+1,sizeof(int)); else memset(cnt,0,sizeof(int)*(GN*GN+1));
  if(!acStart) acStart=malloc(sizeof(int)*(GN*GN+1));
  long tot=0;
  for(int pass=0;pass<2;pass++){
    if(pass==1){ acStart[0]=0; for(int c=0;c<GN*GN;c++) acStart[c+1]=acStart[c]+cnt[c]; tot=acStart[GN*GN]; if(tot>acCap){acCap=tot*2; acList=realloc(acList,sizeof(int)*acCap);} memset(cnt,0,sizeof(int)*GN*GN); }
    for(int k=0;k<nA;k++){
      double mnx=fmin(ax1[k],ax2[k])-1e-6, mxx=fmax(ax1[k],ax2[k])+1e-6, mny=fmin(ay1[k],ay2[k])-1e-6, mxy=fmax(ay1[k],ay2[k])+1e-6;
      int c0=cid(mnx,mny), c1=cid(mxx,mxy); int x0=c0%GN,y0=c0/GN,x1=c1%GN,y1=c1/GN;
      for(int y=y0;y<=y1;y++) for(int x=x0;x<=x1;x++){ int c=y*GN+x; if(pass==0) cnt[c]++; else acList[acStart[c]+cnt[c]++]=k; }
    }
  }
}

// ---- D4 maps: image segment index and side flip ----
static int (*imgS)[24]; static unsigned char (*flipS)[24]; static int capI=0;
static int GM=4, NGR=8; static double GC[12]={1,0,-1,0}, GS_[12]={0,1,0,-1}; static double WTAN=1.0;
static void setGroup(int m){ GM=m; NGR=2*m; for(int k=0;k<m;k++){ long double a=2.0L*3.14159265358979323846264338327950288L*k/m; GC[k]=(double)cosl(a); GS_[k]=(double)sinl(a); }
  // snap to exact values so that every group element maps the lattice of images consistently:
  // 0, +-1/2, +-1 exactly, and every irrational value of the same magnitude shares one correctly-rounded double
  for(int k=0;k<m;k++){ double*v[2]={&GC[k],&GS_[k]}; for(int q=0;q<2;q++){ double x=*v[q], ax=fabs(x);
      if(ax<1e-15) *v[q]=0; else if(fabs(ax-0.5)<1e-15) *v[q]=copysign(0.5,x); else if(fabs(ax-1)<1e-15) *v[q]=copysign(1.0,x);
      else { for(int j=0;j<m;j++){ double y=fabs(GC[j]); if(fabs(y-ax)<1e-15){ *v[q]=copysign(y,x); break; } y=fabs(GS_[j]); if(fabs(y-ax)<1e-15){ *v[q]=copysign(y,x); break; } } } } }
  WTAN=(double)tanl(3.14159265358979323846264338327950288L/m); }
static inline void gmap(int g,double x,double y,double*X,double*Y){ int k=g%GM; double a=GC[k]*x-GS_[k]*y, b=GS_[k]*x+GC[k]*y; if(g>=GM) a=-a; *X=a; *Y=b; }
static void buildSym(){
  if(nS>capI){capI=nS*2; imgS=realloc(imgS,sizeof(int)*24*capI); flipS=realloc(flipS,24*capI);}
  #pragma omp parallel for num_threads(NT) schedule(static)
  for(int o=0;o<nS;o++) for(int g=0;g<NGR;g++){ double a,b,c,d; gmap(g,S[o].x1,S[o].y1,&a,&b); gmap(g,S[o].x2,S[o].y2,&c,&d); double mx=(a+c)/2,my=(b+d)/2; int f=-1; unsigned char fl=0;
    GRID_FOR(&gS,mx,my,0.001,j){ if(f>=0) break; if(fabs(S[j].x1-a)+fabs(S[j].y1-b)+fabs(S[j].x2-c)+fabs(S[j].y2-d)<1e-6){f=j;fl=0;} else if(fabs(S[j].x1-c)+fabs(S[j].y1-d)+fabs(S[j].x2-a)+fabs(S[j].y2-b)<1e-6){f=j;fl=1;} } GRID_END
    imgS[o][g]=f; flipS[o][g]=fl; }
}
static long symMiss=0; static int WEDGE=1, DEBUG=0;
static inline uint64_t hashIds(int*v,int n){ uint64_t h=1469598103934665603ULL; for(int i=0;i<n;i++){ h^=(uint64_t)v[i]+0x9e3779b97f4a7c15ULL; h*=1099511628211ULL; } return h; }
static uint64_t canonKey(int*ids,int n,int*gout){
  if(!WEDGE){ *gout=0; return hashIds(ids,n); }
  uint64_t best=0; int ok=1; int tmp[20000]; *gout=0;
  for(int g=0;g<NGR;g++){ for(int i=0;i<n;i++){ int o=ids[i]/3, sd=ids[i]%3; int o2=imgS[o][g]; if(o2<0){ok=0;break;} if(sd<2 && flipS[o][g]) sd=1-sd; tmp[i]=3*o2+sd; } if(!ok) break;
    qsort(tmp,n,sizeof(int),cmpInt0); uint64_t h=hashIds(tmp,n); if(g==0||h<best){ best=h; *gout=g; } }
  if(!ok){ __atomic_add_fetch(&symMiss,1,__ATOMIC_RELAXED); return hashIds(ids,n); }
  return best;
}

// ---- per-thread evaluation state ----
typedef struct{uint64_t key; double score; int score1; double a[4], b[4]; double omin,omax, dx,dy; Pert pt; int used;} Ent;
typedef struct{Ent*tab;int cap,n,best; double*ln; int nln,capln;} Tab;
static void tabReset(Tab*T){ if(!T->cap){T->cap=1<<10; T->tab=calloc(T->cap,sizeof(Ent));} else memset(T->tab,0,T->cap*sizeof(Ent)); T->n=0; T->nln=0; }
static void addLine(Tab*T,double px,double py,double dx,double dy){ if(T->nln==T->capln){T->capln=T->capln?T->capln*2:256; T->ln=realloc(T->ln,sizeof(double)*4*T->capln);} double*q=T->ln+4*T->nln++; q[0]=px;q[1]=py;q[2]=dx;q[3]=dy; }
static inline double dirAng(double dx,double dy){ double a=atan2(dy,dx); if(a<0)a+=M_PI; if(a>=M_PI-1e-12)a-=M_PI; return a; }
// orient segment s along (dx,dy)
static inline void orient(double*s,double dx,double dy){ if((s[2]-s[0])*dx+(s[3]-s[1])*dy<0){ double t; t=s[0];s[0]=s[2];s[2]=t; t=s[1];s[1]=s[3];s[3]=t; } }
static void mergeEnt(Ent*o,Ent*e){
  if(e->score>o->score+1e-9 || (fabs(e->score-o->score)<=1e-9 && e->score1>o->score1)){ *o=*e; return; }
  if(e->score<o->score-1e-9 || e->score1<o->score1) return;
  double cr=o->dx*e->dy-o->dy*e->dx;
  if(fabs(cr)<1e-9){ // parallel: widen the band of equally good positions
    double nx=-o->dy, ny=o->dx; double ea[4],eb[4]; memcpy(ea,e->a,32); memcpy(eb,e->b,32); orient(ea,o->dx,o->dy); orient(eb,o->dx,o->dy);
    double oa=nx*(ea[0]+ea[2])/2+ny*(ea[1]+ea[3])/2, ob=nx*(eb[0]+eb[2])/2+ny*(eb[1]+eb[3])/2;
    if(oa<o->omin-1e-12){o->omin=oa; memcpy(o->a,ea,32);} if(ob<o->omin-1e-12){o->omin=ob; memcpy(o->a,eb,32);}
    if(oa>o->omax+1e-12){o->omax=oa; memcpy(o->b,ea,32);} if(ob>o->omax+1e-12){o->omax=ob; memcpy(o->b,eb,32);}
    return; }
  if(dirAng(e->dx,e->dy)<dirAng(o->dx,o->dy)-1e-12) *o=*e;  // order-independent tie break
}
static void tabPut(Tab*T,Ent e){ e.used=1;
  if(T->n*2>T->cap){ int oc=T->cap; Ent*old=T->tab; T->cap*=2; T->tab=calloc(T->cap,sizeof(Ent)); T->n=0; for(int i=0;i<oc;i++) if(old[i].used){ Ent x=old[i]; uint64_t h=x.key%T->cap; while(T->tab[h].used) h=(h+1)%T->cap; T->tab[h]=x; T->n++; } free(old); }
  uint64_t h=e.key%T->cap; while(T->tab[h].used && T->tab[h].key!=e.key) h=(h+1)%T->cap;
  if(!T->tab[h].used){ e.used=1; T->tab[h]=e; T->n++; } else mergeEnt(&T->tab[h],&e);
}
typedef struct{double t0,t1; int a; double d0; int d1;} Hit;
static int cmpHit(const void*x,const void*y){ const Hit*p=x,*q=y; if(p->t0<q->t0-TOL) return -1; if(p->t0>q->t0+TOL) return 1; if(p->t1<q->t1-1e-12) return -1; if(p->t1>q->t1+1e-12) return 1; return p->a-q->a; }
typedef struct{ long evals,pairsAll; Tab T; Hit hits[20000]; int sel[20000]; int *stamp; int stampCap, stampV; } Ctx;
static Ctx CX[NT];
typedef struct{int cov,i,j;} PR;
typedef struct{ double *st,*en; int cap; PR*pr; int np,pcap; } AW;
static AW AWS[NT];
static int cmpD(const void*a,const void*b){ double x=*(double*)a,y=*(double*)b; return x<y?-1:x>y?1:0; }
static int cmpPR(const void*a,const void*b){ const PR*p=a,*q=b; if(p->cov!=q->cov) return q->cov-p->cov; if(p->i!=q->i) return p->i-q->i; return p->j-q->j; }
static int upperB(double*a,int n,double x){ int lo=0,hi=n; while(lo<hi){int m=(lo+hi)/2; if(a[m]<=x) lo=m+1; else hi=m;} return lo; }
static int lowerB(double*a,int n,double x){ int lo=0,hi=n; while(lo<hi){int m=(lo+hi)/2; if(a[m]<x) lo=m+1; else hi=m;} return lo; }
// window test: t_j - t_i <= L  (symbolically)
static inline int inWin(Hit*i,Hit*j){ double d0=j->t0-i->t0; if(d0<L-TOL) return 1; if(d0>L+TOL) return 0; return (j->t1-i->t1)<=1e-12; }
// line through base point p, direction d, perturbed by  s*eps*n (shift) or rotation r*eps about p
static void evalLine(Ctx*C,double px,double py,double dx,double dy,int ps,int pr){
  Tab*T=&C->T; Hit*hits=C->hits; int*sel=C->sel;
  if(C->stampCap<capA){ C->stampCap=capA; C->stamp=realloc(C->stamp,sizeof(int)*capA); memset(C->stamp,0,sizeof(int)*capA); C->stampV=0; }
  C->stampV++; if(C->stampV==0x7fffffff){ memset(C->stamp,0,sizeof(int)*C->stampCap); C->stampV=1; }
  int nh=0; double cang=atan2(dy,dx); double nx=-dy, ny=dx;
  double qx0=px-dx*L, qy0=py-dy*L, qx1=px+dx*L, qy1=py+dy*L;
  int c0=cid(fmin(qx0,qx1)-1e-6,fmin(qy0,qy1)-1e-6), c1=cid(fmax(qx0,qx1)+1e-6,fmax(qy0,qy1)+1e-6);
  int x0=c0%GN,y0=c0/GN,x1=c1%GN,y1=c1/GN; const double half=CS*0.70711+1e-6;
  for(int y=y0;y<=y1;y++) for(int x=x0;x<=x1;x++){
    double ccx=(x+0.5)*CS-GOFF, ccy=(y+0.5)*CS-GOFF; if(fabs(dx*(ccy-py)-dy*(ccx-px))>half) continue;
    int c=y*GN+x;
    for(int q=acStart[c];q<acStart[c+1];q++){ int k=acList[q]; if(C->stamp[k]==C->stampV) continue; C->stamp[k]=C->stampV;
      double Ax=ax1[k],Ay=ay1[k],Bx=ax2[k],By=ay2[k], vx=Bx-Ax, vy=By-Ay;
      double a0=nx*(Ax-px)+ny*(Ay-py), b0=nx*(Bx-px)+ny*(By-py);
      double a1=-ps-pr*(dx*(Ax-px)+dy*(Ay-py)), b1=-ps-pr*(dx*(Bx-px)+dy*(By-py));
      if(sgnE(a0,a1)*sgnE(b0,b1)>=0) continue;
      double t0,t1, vd=vx*dx+vy*dy;
      if(fabs(a0)>TOL&&fabs(b0)>TOL){ double u0=a0/(a0-b0); t0=dx*(Ax+u0*vx-px)+dy*(Ay+u0*vy-py); double u1=(a0*b1-a1*b0)/((a0-b0)*(a0-b0)); t1=u1*vd; }
      else if(fabs(a0)<=TOL&&fabs(b0)>TOL){ t0=dx*(Ax-px)+dy*(Ay-py); t1=(-a1/b0)*vd; }
      else if(fabs(b0)<=TOL&&fabs(a0)>TOL){ t0=dx*(Bx-px)+dy*(By-py); t1=(-b1/a0)*(-vd); }
      else { t0=0; t1=0; }  // arm lying on the line, crossed by the rotation at p
      if(t0>L+TOL || (t0>L-TOL && t1>1e-12)) continue;
      if(t0<-L-TOL || (t0<-L+TOL && t1<-1e-12)) continue;
      Seg*o=&S[aown[k]]; double oa=atan2(o->y2-o->y1,o->x2-o->x1); double D=cang-oa;
      double d=fmod(fabs(D),M_PI); int sl=(D>=0)?1:-1; if(d>M_PI-d){ d=M_PI-d; sl=-sl; }
      hits[nh++]=(Hit){t0,t1,k,d,sl*pr}; }
  }
  if(nh==0) return; qsort(hits,nh,sizeof(Hit),cmpHit);
  int bw=0,bs=0; for(int i=0,j=0;i<nh;i++){ if(j<i)j=i; while(j<nh && inWin(&hits[i],&hits[j])) j++; if(j-i>bw){bw=j-i;bs=i;} }
  if(bw<T->best) return;
  GRID_FOR(&gS,px,py,2*L,j){ if(hypot(smx[j]-px,smy[j]-py)>2*L) continue; double d1=fabs(dx*(S[j].y1-py)-dy*(S[j].x1-px)), d2=fabs(dx*(S[j].y2-py)-dy*(S[j].x2-px)); if(d1<0.05&&d2<0.05) return; } GRID_END
  for(int i=0;i<bw;i++) sel[i]=aown[hits[bs+i].a]; qsort(sel,bw,sizeof(int),cmpInt); for(int i=1;i<bw;i++) if(sel[i]==sel[i-1]) return;
  if(bw>T->best){ T->best=bw; tabReset(T); }
  for(int i=0;i<bw;i++) sel[i]=aid[hits[bs+i].a]; qsort(sel,bw,sizeof(int),cmpInt);
  int g=0; uint64_t h=canonKey(sel,bw,&g);
  double sc0=1e9; int sc1=0; for(int i=0;i<bw;i++){ Hit*q=&hits[bs+i]; if(q->d0<sc0-1e-9 || (fabs(q->d0-sc0)<=1e-9 && q->d1<sc1)){ sc0=q->d0; sc1=q->d1; } }
  double mid=(hits[bs].t0+hits[bs+bw-1].t0)/2, cx=px+dx*mid, cy=py+dy*mid;
  Ent e; memset(&e,0,sizeof e); e.key=h; e.score=sc0; e.score1=sc1;
  double A,B,C2,D; gmap(g,cx-dx*L/2,cy-dy*L/2,&A,&B); gmap(g,cx+dx*L/2,cy+dy*L/2,&C2,&D);
  double gdx=C2-A, gdy=D-B, gn=hypot(gdx,gdy); gdx/=gn; gdy/=gn; if(gdy<-1e-12||(fabs(gdy)<=1e-12&&gdx<0)){gdx=-gdx;gdy=-gdy;}
  e.dx=gdx; e.dy=gdy; e.a[0]=A;e.a[1]=B;e.a[2]=C2;e.a[3]=D; orient(e.a,gdx,gdy); memcpy(e.b,e.a,32);
  e.omin=e.omax=-gdy*(A+C2)/2+gdx*(B+D)/2;
  { int det=(g>=GM)?-1:1; double X,Y,U,V; gmap(g,px,py,&X,&Y); gmap(g,dx,dy,&U,&V); e.pt=(Pert){X,Y,U,V,det*ps,det*pr}; }
  tabPut(T,e); addLine(T,px,py,dx,dy);
}

// ---- cell cache ----
static int *cbest; static int *cn,*ccap; static Ent **ce; static double **cl; static int *cln,*clcap; static unsigned char *dirty;
static int firstStep=1, FULL=0;
static double *ex,*ey; static int capE=0;
typedef struct{double x1,y1,x2,y2;} Piece;
static Piece *chg; static int nchg=0, capchg=0;
static void addChg(double a,double b,double c,double d){ if(nchg==capchg){capchg=capchg?capchg*2:256; chg=realloc(chg,sizeof(Piece)*capchg);} chg[nchg++]=(Piece){a,b,c,d}; }
static double ptSegDist(double px,double py,Piece*p){ double vx=p->x2-p->x1, vy=p->y2-p->y1, l2=vx*vx+vy*vy; double t=l2>0?((px-p->x1)*vx+(py-p->y1)*vy)/l2:0; if(t<0)t=0; if(t>1)t=1; return hypot(px-p->x1-t*vx, py-p->y1-t*vy); }
static int *bidx,*bcell; static int capB=0;
static int cmpB(const void*a,const void*b){ int i=*(int*)a,j=*(int*)b; if(bcell[i]!=bcell[j]) return bcell[i]-bcell[j]; return i-j; }
typedef struct{int j; double x,y;} Nb;
static int cmpNb(const void*a,const void*b){ const Nb*p=a,*q=b; if(p->x<q->x)return -1; if(p->x>q->x)return 1; if(p->y<q->y)return -1; if(p->y>q->y)return 1; return 0; }
static long dirtyCells=0, evalBases=0; static int bestCnt=0;
static Nb NBUF[NT][1<<16];

static int step(){
  buildArms(); if(WEDGE) buildSym();
  if(!cbest){ cbest=calloc(GN*GN,sizeof(int)); cn=calloc(GN*GN,sizeof(int)); ccap=calloc(GN*GN,sizeof(int)); ce=calloc(GN*GN,sizeof(Ent*)); dirty=calloc(GN*GN,1); cl=calloc(GN*GN,sizeof(double*)); cln=calloc(GN*GN,sizeof(int)); clcap=calloc(GN*GN,sizeof(int)); }
  // ---- changed geometry since last step ----
  nchg=0;
  if(!firstStep && !FULL){
    for(int o=0;o<nS;o++){
      double rx=S[o].x2-S[o].x1, ry=S[o].y2-S[o].y1;
      if(o>=prevNS){ addChg(S[o].x1,S[o].y1,S[o].x2,S[o].y2); continue; }
      if(ptmx[o]<0){ if(tmx[o]>=0) addChg(S[o].x1,S[o].y1,S[o].x2,S[o].y2); continue; }
      if(tmn[o]<ptmn[o]-1e-12) addChg(S[o].x1+rx*tmn[o],S[o].y1+ry*tmn[o],S[o].x1+rx*ptmn[o],S[o].y1+ry*ptmn[o]);
      if(tmx[o]>ptmx[o]+1e-12) addChg(S[o].x1+rx*ptmx[o],S[o].y1+ry*ptmx[o],S[o].x1+rx*tmx[o],S[o].y1+ry*tmx[o]);
    }
  }
  memcpy(ptmn,tmn,8*nS); memcpy(ptmx,tmx,8*nS);
  // ---- mark dirty cells ----
  if(firstStep||FULL) memset(dirty,1,GN*GN);
  else {
    memset(dirty,0,GN*GN);
    const double R=L+0.06+CS*0.70711;
    for(int p=0;p<nchg;p++){ Piece*q=&chg[p];
      int c0=cid(fmin(q->x1,q->x2)-R,fmin(q->y1,q->y2)-R), c1=cid(fmax(q->x1,q->x2)+R,fmax(q->y1,q->y2)+R);
      for(int y=c0/GN;y<=c1/GN;y++) for(int x=c0%GN;x<=c1%GN;x++){ int c=y*GN+x; if(dirty[c]) continue; if(ptSegDist((x+0.5)*CS-GOFF,(y+0.5)*CS-GOFF,q)<=R) dirty[c]=1; }
    }
    // stored entries now lying along a new segment -> recompute that cell
    for(int o=prevNS;o<nS;o++){ double mx=smx[o],my=smy[o]; double R2=2*L+CS;
      int c0=cid(mx-R2,my-R2), c1=cid(mx+R2,my+R2);
      for(int y=c0/GN;y<=c1/GN;y++) for(int x=c0%GN;x<=c1%GN;x++){ int c=y*GN+x; if(dirty[c]) continue;
        for(int k=0;k<cln[c];k++){ double*q=cl[c]+4*k; if(hypot(mx-q[0],my-q[1])>2*L) continue;
          double d1=fabs(q[2]*(S[o].y1-q[1])-q[3]*(S[o].x1-q[0])), d2=fabs(q[2]*(S[o].y2-q[1])-q[3]*(S[o].x2-q[0])); if(d1<0.05&&d2<0.05){ dirty[c]=1; break; } } }
    }
  }
  prevNS=nS; firstStep=0;
  for(int c=0;c<GN*GN;c++) if(dirty[c]){ cbest[c]=0; cn[c]=0; cln[c]=0; dirtyCells++; }
  // ---- bases: arm endpoints inside the wedge 0<=y<=x ----
  int nE=2*nA; if(nE>capE){capE=nE*2; ex=realloc(ex,8*capE); ey=realloc(ey,8*capE);}
  for(int k=0;k<nA;k++){ex[2*k]=ax1[k];ey[2*k]=ay1[k];ex[2*k+1]=ax2[k];ey[2*k+1]=ay2[k];}
  gridBuild(&gE,L,nE,ex,ey);
  if(nE>capB){capB=nE*2; bidx=realloc(bidx,4*capB); bcell=realloc(bcell,4*capB);}
  int nb=0; for(int i=0;i<nE;i++){ if(WEDGE && !(ey[i]>=-1e-9 && ey[i]<=ex[i]*WTAN+1e-9 && ex[i]>=-1e-9)) continue; int c=cid(ex[i],ey[i]); if(!dirty[c]) continue; bcell[i]=c; bidx[nb++]=i; }
  qsort(bidx,nb,sizeof(int),cmpB); evalBases+=nb;
  // group starts
  int *gs=malloc(sizeof(int)*(nb+1)); int ng=0; for(int k=0;k<nb;k++) if(k==0||bcell[bidx[k]]!=bcell[bidx[k-1]]) gs[ng++]=k; gs[ng]=nb;
  const double e=getenv("PERT")?atof(getenv("PERT")):1e-5;
  #pragma omp parallel for num_threads(NT) schedule(dynamic,1)
  for(int g=0;g<ng;g++){
    int tid=omp_get_thread_num(); Ctx*C=&CX[tid]; C->T.best=0; tabReset(&C->T);
    Nb*nbuf=NBUF[tid]; AW*W=&AWS[tid]; W->np=0;
    for(int k=gs[g];k<gs[g+1];k++){ int i=bidx[k]; int nn=0; double px=ex[i], py=ey[i];
      // --- angular upper bound: for each direction, how many arms can a line through p (|t|<=L) meet at most
      if(C->stampCap<capA){ C->stampCap=capA; C->stamp=realloc(C->stamp,sizeof(int)*capA); memset(C->stamp,0,sizeof(int)*capA); C->stampV=0; }
      C->stampV++; if(C->stampV==0x7fffffff){ memset(C->stamp,0,sizeof(int)*C->stampCap); C->stampV=1; }
      int ns=0, ne=0, full=0; const double R=L+1e-7, PAD=1e-9;
      int c0=cid(px-R,py-R), c1=cid(px+R,py+R);
      for(int y=c0/GN;y<=c1/GN;y++) for(int x=c0%GN;x<=c1%GN;x++){ int c=y*GN+x;
        for(int q=acStart[c];q<acStart[c+1];q++){ int a=acList[q]; if(C->stamp[a]==C->stampV) continue; C->stamp[a]=C->stampV;
          double Ax=ax1[a]-px, Ay=ay1[a]-py, vx=ax2[a]-ax1[a], vy=ay2[a]-ay1[a];
          double vv=vx*vx+vy*vy; if(vv<1e-24){ vx=vy=0; vv=1; }   // (near) zero-length piece: treated as a point, generously
          // distance from p to the arm
          double u=-(Ax*vx+Ay*vy)/vv; if(u<0)u=0; if(u>1)u=1; double qx=Ax+u*vx, qy=Ay+u*vy; double dist=hypot(qx,qy);
          if(dist>R) continue;
          if(dist<1e-7){ full++; continue; }
          // clip to disk of radius R
          double b=Ax*vx+Ay*vy, cc=Ax*Ax+Ay*Ay-R*R, disc=b*b-vv*cc; if(disc<0) disc=0; double sq=sqrt(disc);
          double u0=(-b-sq)/vv, u1=(-b+sq)/vv; if(u0<0)u0=0; if(u1>1)u1=1; if(u0>u1){ double m=(u0+u1)/2; u0=u1=m; }
          double f1=atan2(Ay+u0*vy,Ax+u0*vx), f2=atan2(Ay+u1*vy,Ax+u1*vx); double dl=f2-f1; while(dl>M_PI)dl-=2*M_PI; while(dl<=-M_PI)dl+=2*M_PI;
          double st=dl>=0?f1:f2, len=fabs(dl)+2*PAD; st-=PAD;
          if(len>=M_PI){ full++; continue; }
          st=fmod(st,M_PI); if(st<0) st+=M_PI;
          if(ns+2>W->cap){ W->cap=W->cap?W->cap*2:4096; W->st=realloc(W->st,8*W->cap); W->en=realloc(W->en,8*W->cap); }
          if(st+len<M_PI){ W->st[ns++]=st; W->en[ne++]=st+len; }
          else { W->st[ns++]=st; W->en[ne++]=M_PI; W->st[ns++]=0; W->en[ne++]=st+len-M_PI; }
        } }
      qsort(W->st,ns,8,cmpD); qsort(W->en,ne,8,cmpD);
      GRID_FOR(&gE,px,py,L,j){ if(j==i) continue; double dx=ex[j]-px, dy=ey[j]-py, n=hypot(dx,dy); if(n<1e-7||n>L) continue; if(nn<(1<<16)) nbuf[nn++]=(Nb){j,ex[j],ey[j]}; } GRID_END
      for(int q=0;q<nn;q++){ int j=nbuf[q].j; double th=atan2(ey[j]-py,ex[j]-px); th=fmod(th,M_PI); if(th<0) th+=M_PI;
        int cov=full+upperB(W->st,ns,th)-lowerB(W->en,ne,th);
        if(W->np==W->pcap){ W->pcap=W->pcap?W->pcap*2:65536; W->pr=realloc(W->pr,sizeof(PR)*W->pcap); }
        W->pr[W->np++]=(PR){cov,i,j}; }
    }
    // evaluate the most promising directions first; stop once the bound drops below the best found
    qsort(W->pr,W->np,sizeof(PR),cmpPR);
    for(int q=0;q<W->np;q++){ PR*r=&W->pr[q]; if(r->cov<C->T.best) break; int i=r->i, j=r->j;
      double dx=ex[j]-ex[i], dy=ey[j]-ey[i], n=hypot(dx,dy); dx/=n; dy/=n; C->evals++;
      evalLine(C,ex[i],ey[i],dx,dy,1,0); evalLine(C,ex[i],ey[i],dx,dy,-1,0); evalLine(C,ex[i],ey[i],dx,dy,0,1); evalLine(C,ex[i],ey[i],dx,dy,0,-1); }
    C->pairsAll+=W->np;
    int c=bcell[bidx[gs[g]]]; cbest[c]=C->T.best; int m=0;
    if(DEBUG>1) for(int h=0;h<C->T.cap;h++) if(C->T.tab[h].used) fprintf(stderr,"CELL %d best %d key %llx sc %.6f\n",c,C->T.best,(unsigned long long)C->T.tab[h].key,C->T.tab[h].score);
    if(ccap[c]<C->T.n){ ccap[c]=C->T.n*2; ce[c]=realloc(ce[c],sizeof(Ent)*ccap[c]); }
    for(int h=0;h<C->T.cap;h++) if(C->T.tab[h].used) ce[c][m++]=C->T.tab[h];
    cn[c]=m;
    if(clcap[c]<C->T.nln){ clcap[c]=C->T.nln*2; cl[c]=realloc(cl[c],sizeof(double)*4*clcap[c]); } memcpy(cl[c],C->T.ln,sizeof(double)*4*C->T.nln); cln[c]=C->T.nln;
  }
  free(gs);
  // ---- merge cells ----
  int best=0; for(int c=0;c<GN*GN;c++) if(cn[c]&&cbest[c]>best) best=cbest[c];
  Tab M={0}; tabReset(&M);
  for(int c=0;c<GN*GN;c++) if(cn[c]&&cbest[c]==best) for(int k=0;k<cn[c];k++) tabPut(&M,ce[c][k]);
  // deterministic order of accepted entries: sort by center
  Ent*list=malloc(sizeof(Ent)*(M.n+1)); int nl=0; for(int h=0;h<M.cap;h++) if(M.tab[h].used) list[nl++]=M.tab[h];
  long nband=0; for(int a=0;a<nl;a++){ Ent*t=&list[a]; if(t->omax>t->omin+1e-12){ nband++; for(int q=0;q<4;q++) t->a[q]=(t->a[q]+t->b[q])/2; t->pt=(Pert){0,0,0,0,0,0}; } }
  if(DEBUG) fprintf(stderr,"bands %ld\n",nband);
  if(DEBUG){ fprintf(stderr,"best %d entries %d\n",best,nl); for(int a=0;a<nl;a++) fprintf(stderr,"  %.6f %.6f %.6f %.6f  sc %.6f%+d band %.5f\n",list[a].a[0],list[a].a[1],list[a].a[2],list[a].a[3],list[a].score,list[a].score1,list[a].omax-list[a].omin); }
  int added=0; Seg*acc=malloc(sizeof(Seg)*(nl+1)); Pert*accp=malloc(sizeof(Pert)*(nl+1)); int na=0;
  for(int a=0;a<nl;a++){ Ent*t=&list[a]; double cx=(t->a[0]+t->a[2])/2, cy=(t->a[1]+t->a[3])/2, dx=t->a[2]-t->a[0], dy=t->a[3]-t->a[1]; int dup=0;
    for(int k=0;k<na;k++){ double ox=(acc[k].x1+acc[k].x2)/2, oy=(acc[k].y1+acc[k].y2)/2; double cr=dx*(acc[k].y2-acc[k].y1)-dy*(acc[k].x2-acc[k].x1); if(hypot(cx-ox,cy-oy)<DUPTOL && fabs(cr)<DUPTOL){dup=1;break;} }
    if(!dup){ accp[na]=t->pt; acc[na++]=(Seg){t->a[0],t->a[1],t->a[2],t->a[3]}; } }
  for(int k=0;k<na;k++){ for(int g=0;g<(WEDGE?NGR:1);g++){ double p[4]={acc[k].x1,acc[k].y1,acc[k].x2,acc[k].y2}, q[4];
      for(int e2=0;e2<2;e2++){ double X,Y; gmap(g,p[2*e2],p[2*e2+1],&X,&Y); q[2*e2]=X; q[2*e2+1]=Y; }
      int dup=0; double qmx=(q[0]+q[2])/2, qmy=(q[1]+q[3])/2;
      GRID_FOR(&gS,qmx,qmy,0.01,s){ double a=fabs(S[s].x1-q[0])+fabs(S[s].y1-q[1])+fabs(S[s].x2-q[2])+fabs(S[s].y2-q[3]), b=fabs(S[s].x1-q[2])+fabs(S[s].y1-q[3])+fabs(S[s].x2-q[0])+fabs(S[s].y2-q[1]); if(a<DUPTOL||b<DUPTOL){dup=1;break;} } GRID_END
      if(!dup) for(int s=prevNS;s<nS;s++){ double a=fabs(S[s].x1-q[0])+fabs(S[s].y1-q[1])+fabs(S[s].x2-q[2])+fabs(S[s].y2-q[3]), b=fabs(S[s].x1-q[2])+fabs(S[s].y1-q[3])+fabs(S[s].x2-q[0])+fabs(S[s].y2-q[1]); if(a<DUPTOL||b<DUPTOL){dup=1;break;} }
      if(!dup){ addSeg(q[0],q[1],q[2],q[3]); Pert z=accp[k]; int det=(g>=GM)?-1:1; double X,Y,U,V; gmap(g,z.px,z.py,&X,&Y); gmap(g,z.dx,z.dy,&U,&V); P[nS-1]=(Pert){X,Y,U,V,det*z.s,det*z.r}; added++; } } }
  free(acc); free(accp); free(list); free(M.tab);
  bestCnt=best; return added;
}

int main(int argc,char**argv){
  int steps=argc>1?atoi(argv[1]):500; double tlimit=argc>2?atof(argv[2]):1e9; FULL=argc>3?atoi(argv[3]):0; if(getenv("NOWEDGE")) WEDGE=0; setGroup(getenv("SYMM")?atoi(getenv("SYMM")):4); if(getenv("DEBUG")) DEBUG=atoi(getenv("DEBUG"));
  FILE*f=fopen("segs.txt","r"); int done=0;
  if(f){ int ns; if(fscanf(f,"%d %d",&done,&ns)==2){ for(int i=0;i<ns;i++){double a,b,c,d,e1,e2,e3,e4; int s1,r1; if(fscanf(f,"%lf %lf %lf %lf %lf %lf %lf %lf %d %d",&a,&b,&c,&d,&e1,&e2,&e3,&e4,&s1,&r1)!=10) break; addSeg(a,b,c,d); P[nS-1]=(Pert){e1,e2,e3,e4,s1,r1};} } fclose(f); }
  if(nS==0){ int m=getenv("START")?atoi(getenv("START")):0; if(m>0){ for(int q=0;q<m;q++){ if(WEDGE && GM==2*m){ double a,b,c,d; gmap(q,-1,0,&a,&b); gmap(q,1,0,&c,&d); addSeg(a,b,c,d); }   // exact images of the first segment under the enforced group
      else { double a=M_PI*q/m; addSeg(-cos(a),-sin(a),cos(a),sin(a)); } } } else { addSeg(0,-1,0,1); addSeg(-1,0,1,0); } done=1; }
  prevNS=nS;
  double t0=omp_get_wtime(); FILE*lg=fopen("log.txt","a");
  while(done<steps){ double ts=omp_get_wtime(); long db=dirtyCells, eb=evalBases; int a=step(); done++; double el=omp_get_wtime()-t0;
    fprintf(lg,"%d %d %d %d %.2f %.2f %ld %ld\n",done,a,bestCnt,nS,el,omp_get_wtime()-ts,dirtyCells-db,evalBases-eb); fflush(lg);
    FILE*o=fopen("segs.tmp","w"); fprintf(o,"%d %d\n",done,nS); for(int i=0;i<nS;i++) fprintf(o,"%.17g %.17g %.17g %.17g %.17g %.17g %.17g %.17g %d %d\n",S[i].x1,S[i].y1,S[i].x2,S[i].y2,P[i].px,P[i].py,P[i].dx,P[i].dy,P[i].s,P[i].r); fclose(o); rename("segs.tmp","segs.txt");
    printf("%d단계  선분 %d개  이번 단계 %.1f초  누적 %.0f초\n",done,nS,omp_get_wtime()-ts,el); fflush(stdout);
    if(a==0||el>tlimit) break; }
  { long ev=0,pa=0; for(int q=0;q<NT;q++){ev+=CX[q].evals;pa+=CX[q].pairsAll;} fprintf(stderr,"pairs %ld evaluated %ld\n",pa,ev); } printf("done %d steps, %d segs, %.1fs symMiss %ld\n",done,nS,omp_get_wtime()-t0,symMiss); return 0;
}
