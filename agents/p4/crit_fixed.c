// P4 FIXED COPY of P2's crit.c (env ORIGPAD=1 restores P2's original, unsound family-C UU pad; for comparison only).
// Fix (L5 Lemma D gap): family C, shape UU, j0=2, w>=1: pad bridge rank is b+1 (=klo-1), not klo.
// Also adds per-n counters of accepted family-C boxes (UU, UU with j0=2).
// P2: proof-grade finite-n criterion for Erdos #883 (see REPORT.md for the statement and the implication proof).
// usage: crit MODE nlo nhi [verbose] [maxfailprint]
//   MODE = E : exact-min pool bounds (2D suffix-min tables of exact coprime counts over actual vertex pairs)
//   MODE = P : product pool bounds  n/3*rho(a)rho(b) - (2/3)2^W2 etc. (Lemma "pool counts"), rho from sorted exact multiset
// For each n prints: n N NT q PASS/FAIL nfailpoints nboxes nevals minslack(of accepted single-point boxes, info) time
// A box = [klo,khi]x[rlo,rhi]x[mlo,mhi]; it passes if some option (shape TU/UU/UU0, j) gives a good (Lemma G) model list.
// Failing single points (k,r,m) are printed (up to maxfailprint).
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <math.h>
#include <time.h>

typedef long long ll;
static int NMAXG;
static int *spf;            // smallest prime factor
static double *rhoAll;      // rho(x) as double (product over p>=5, ascending p)
static int n, N, NT, NE, NS, Mq; // |U|,|T|,|E|,|S|, floor(n/6)
static int mode;            // 0=E 1=P
static int *uval, *tval;    // ascending rank -> value (1-based)
static double *urho, *trho;
static int W1, W2;          // W(n), W2(n)
// E-mode tables
static int *SEv, *STu, *SETT, *SETU, *XTU, *YUU;
#define IX(a,b,w) ((size_t)(a)*(w)+(b))

static int primes5(int x, int *p){ int c=0; while(x>1){int q=spf[x]; while(x%q==0)x/=q; if(q>=5)p[c++]=q;} return c; }
// counts of class members <= y
static inline ll cntE(ll y){ return y/2 - y/6; }
static inline ll cntEv(ll y){ return y/2; }
static inline ll cntT(ll y){ return (y+3)/6; }
static inline ll cntU(ll y){ return (y+5)/6 + (y+1)/6; }
static ll incl(int *P,int w,int which){ // which: 0=E 1=Ev 2=T 3=U ; count of class members <=n coprime to prod P
  ll s=0; for(int msk=0;msk<(1<<w);msk++){ ll d=1; int b=0; for(int i=0;i<w;i++) if(msk>>i&1){d*=P[i];b++;}
    ll y=n/d; ll c= which==0?cntE(y):which==1?cntEv(y):which==2?cntT(y):cntU(y); s+= (b&1)?-c:c; }
  return s; }
static int unionp(int *a,int wa,int *b,int wb,int *o){ int w=0; for(int i=0;i<wa;i++)o[w++]=a[i]; for(int i=0;i<wb;i++){int f=0;for(int j=0;j<wa;j++)if(a[j]==b[i])f=1; if(!f)o[w++]=b[i];} return w; }
static int gcd(int a,int b){while(b){int t=a%b;a=b;b=t;}return a;}

// ---------- W, W2 ----------
static int P5[40];
static void initP5(void){int c=0; for(int x=5;c<40;x++){int ok=1; for(int d=2;d*d<=x;d++) if(x%d==0){ok=0;break;} if(ok)P5[c++]=x;}}
static int Wof(ll x){ ll p=1; int w=0; while(p*P5[w]<=x){p*=P5[w];w++;} return w; }
static int W2best; static ll W2n;
static void w2rec(int idx, ll prod, int cnt, unsigned long long used){ // P1 subsets of first 20
  // greedy P2 from smallest unused
  ll p2=1; int c2=0; for(int i=0;i<40;i++){ if(used>>i&1) continue; if(p2*P5[i]<=W2n){p2*=P5[i];c2++;} else break; }
  if(cnt+c2>W2best) W2best=cnt+c2;
  for(int i=idx;i<20;i++){ if(prod*P5[i]>W2n) break; w2rec(i+1,prod*P5[i],cnt+1,used|(1ULL<<i)); }
}
static int W2of(ll x){ W2best=0; W2n=x; w2rec(0,1,0,0); return W2best; }

// ---------- per-n setup ----------
static int cmpd_u(const void*a,const void*b){ int x=*(int*)a,y=*(int*)b; if(rhoAll[x]<rhoAll[y])return -1; if(rhoAll[x]>rhoAll[y])return 1; return x<y?-1:x>y; }
static void setup_lists(void){
  N=0;NT=0;NE=0;NS=n/6; Mq=n/6;
  for(int x=1;x<=n;x++){ int r=x%6; if(r==1||r==5) uval[++N]=x; else if(r==3) tval[++NT]=x; else if(r==2||r==4) NE++; }
  qsort(uval+1,N,sizeof(int),cmpd_u); qsort(tval+1,NT,sizeof(int),cmpd_u);
  for(int i=1;i<=N;i++) urho[i]=rhoAll[uval[i]];
  for(int i=1;i<=NT;i++) trho[i]=rhoAll[tval[i]];
  W1=Wof(n); W2=W2of(n);
}
// incremental insertion (P mode, n -> n+1 contiguous)
static void insert_sorted(int *val,double *rh,int *cnt,int x){
  int lo=1,hi=*cnt+1; // first position with key > x's key
  while(lo<hi){int mid=(lo+hi)/2; int y=val[mid]; int gt = (rhoAll[y]>rhoAll[x]) || (rhoAll[y]==rhoAll[x] && y>x); if(gt)hi=mid; else lo=mid+1;}
  memmove(val+lo+1,val+lo,sizeof(int)*(*cnt+1-lo)); memmove(rh+lo+1,rh+lo,sizeof(double)*(*cnt+1-lo));
  val[lo]=x; rh[lo]=rhoAll[x]; (*cnt)++;
}
static void add_n(int x){ n=x; int r=x%6; if(r==1||r==5) insert_sorted(uval,urho,&N,x); else if(r==3) insert_sorted(tval,trho,&NT,x); else if(r==2||r==4) NE++;
  NS=n/6; Mq=n/6; W1=Wof(n); W2=W2of(n); }

// E-mode tables
static void build_tables(void){
  int W=N+2, WT=NT+2;
  free(SEv);free(STu);free(SETT);free(SETU);free(XTU);free(YUU);
  SEv=malloc(sizeof(int)*(size_t)W*W); STu=malloc(sizeof(int)*(size_t)W*W);
  SETT=malloc(sizeof(int)*(size_t)WT*WT); SETU=malloc(sizeof(int)*(size_t)WT*W);
  XTU=malloc(sizeof(int)*(size_t)W*WT); YUU=malloc(sizeof(int)*W);
  const int INF=1<<29;
  static int Pu[40000][8]; static int wu[40000]; static int Pt[20000][8]; static int wt[20000];
  for(int i=1;i<=N;i++) wu[i]=primes5(uval[i],Pu[i]);
  for(int i=1;i<=NT;i++) wt[i]=primes5(tval[i],Pt[i]);
  int o[16];
  for(int a=0;a<W;a++) for(int b=0;b<W;b++){ SEv[IX(a,b,W)]=INF; STu[IX(a,b,W)]=INF; }
  for(int a=1;a<=N;a++) for(int b=a+1;b<=N;b++){ int w=unionp(Pu[a],wu[a],Pu[b],wu[b],o);
      int ev=(int)incl(o,w,1), tt=(int)incl(o,w,2); SEv[IX(a,b,W)]=SEv[IX(b,a,W)]=ev; STu[IX(a,b,W)]=STu[IX(b,a,W)]=tt; }
  for(int a=N;a>=1;a--) for(int b=N;b>=1;b--){ size_t i=IX(a,b,W); int v=SEv[i]; if(SEv[IX(a+1,b,W)]<v)v=SEv[IX(a+1,b,W)]; if(SEv[IX(a,b+1,W)]<v)v=SEv[IX(a,b+1,W)]; SEv[i]=v;
      v=STu[i]; if(STu[IX(a+1,b,W)]<v)v=STu[IX(a+1,b,W)]; if(STu[IX(a,b+1,W)]<v)v=STu[IX(a,b+1,W)]; STu[i]=v; }
  for(int a=0;a<WT;a++) for(int b=0;b<WT;b++) SETT[IX(a,b,WT)]=INF;
  for(int a=1;a<=NT;a++) for(int b=a+1;b<=NT;b++){ int w=unionp(Pt[a],wt[a],Pt[b],wt[b],o); int e=(int)incl(o,w,0); SETT[IX(a,b,WT)]=SETT[IX(b,a,WT)]=e; }
  for(int a=NT;a>=1;a--) for(int b=NT;b>=1;b--){ size_t i=IX(a,b,WT); int v=SETT[i]; if(SETT[IX(a+1,b,WT)]<v)v=SETT[IX(a+1,b,WT)]; if(SETT[IX(a,b+1,WT)]<v)v=SETT[IX(a,b+1,WT)]; SETT[i]=v; }
  for(int a=0;a<WT;a++) for(int b=0;b<W;b++) SETU[IX(a,b,W)]=INF;
  for(int a=1;a<=NT;a++) for(int b=1;b<=N;b++){ int w=unionp(Pt[a],wt[a],Pu[b],wu[b],o); SETU[IX(a,b,W)]=(int)incl(o,w,0); }
  for(int a=NT;a>=1;a--) for(int b=N;b>=1;b--){ size_t i=IX(a,b,W); int v=SETU[i]; if(SETU[IX(a+1,b,W)]<v)v=SETU[IX(a+1,b,W)]; if(SETU[IX(a,b+1,W)]<v)v=SETU[IX(a,b+1,W)]; SETU[i]=v; }
  // XTU[k][r] = min over units of rank>=k of the (r+1)-th largest T-rank coprime to u (0 if none)
  for(int r=0;r<WT;r++) XTU[IX(N+1,r,WT)]=INF;
  int *cl=malloc(sizeof(int)*WT);
  for(int R=N;R>=1;R--){ int u=uval[R]; int c=0; for(int a=NT;a>=1;a--) if(gcd(u,tval[a])==1) cl[c++]=a;
    for(int r=0;r<WT;r++){ int v = r<c? cl[r]:0; int pv=XTU[IX(R+1,r,WT)]; XTU[IX(R,r,WT)]= v<pv?v:pv; } }
  free(cl);
  for(int R=1;R<=N;R++) for(int r=0;r<WT;r++) if(XTU[IX(R,r,WT)]>=INF) XTU[IX(R,r,WT)]=0;
  // YUU[k] = min over u with rank R>=k of Y_u(k) = max{ y<=R : (y-1)+#{v: y<=rank(v)<R, gcd(v,u)>1} <= k-2 } (0 if none)
  for(int k=0;k<W;k++) YUU[k]=INF;
  int *F=malloc(sizeof(int)*(N+2));
  for(int R=1;R<=N;R++){ int u=uval[R];
    // F(y) for y=1..R : (y-1)+NC(y,R); NC(y,R)=#{v in [y,R-1] with gcd>1}
    int nc=0; for(int y=R;y>=1;y--){ F[y]=(y-1)+nc; if(y>1 && y-1<R && gcd(uval[y-1],u)>1) nc++; }
    // F nondecreasing in y. For k=1..R: Yu(k)=max y with F(y)<=k-2
    int y=0; for(int k=1;k<=R;k++){ while(y<R && F[y+1]<=k-2) y++; if(y<YUU[k]) YUU[k]=y; }
  }
  free(F);
  for(int k=0;k<W;k++) if(YUU[k]>=INF) YUU[k]=0;
}

// ---------- interval (n'-range) support for P mode ----------
// base data = sorted lists at n_b (urho/trho, sizes N_b,NT_b). A box also carries an n'-range [n1,n2], n_b<=n1.
// unit asc rank i in units(n')  -> value >= urho_b[i-shU] (shU=N(n2)-N_b), clamp rminU
// T code rank a (asc in a list of size NTc=NT(n1)) <-> descending index d=NTc-a+1 -> value >= trho_b[NT_b-d+1], clamp rminT
static int N_b, NT_b, shU, NTc, NThi; static double nL, rminU, rminT; static int Wh;
static inline ll cntUn(ll x){ return (x+5)/6+(x+1)/6; }
static inline double UV(int i){ int ii=i-shU; return ii>=1? urho[ii] : rminU; }
static inline double TV(int a){ int ii=NT_b-NTc+a; return ii>=1? trho[ii] : rminT; }
// ---------- pool lower bounds (before deletions) ----------
static double eE,eEv,eT; // P-mode error terms
static inline ll pceil(double x){ return (ll)ceil(x-1e-7); }
static inline ll lbEv(int a,int b){ if(!mode) return SEv[IX(a,b,N+2)]; return pceil(nL/2.0*UV(a)*UV(b)-eEv); }
static inline ll lbTu(int a,int b){ if(!mode) return STu[IX(a,b,N+2)]; return pceil(nL/6.0*UV(a)*UV(b)-eT); }
static inline ll lbETT(int a,int b){ if(!mode) return SETT[IX(a,b,NT+2)]; return pceil(nL/3.0*TV(a)*TV(b)-eE); }
static inline ll lbETU(int a,int u){ if(!mode) return SETU[IX(a,u,N+2)]; return pceil(nL/3.0*TV(a)*UV(u)-eE); }
static int xTU(int k,int r){ // T-rank lower bound for tau_def (0 = no guarantee)
  if(!mode) return XTU[IX(k,r,NT+2)];
  ll L=pceil(nL/6.0*UV(k)-0.5*(double)(1<<Wh)); ll x=(ll)NTc-NThi+L-r; if(x<1) return 0; if(x>NTc) x=NTc; return (int)x; }
static int yUU(int k){
  if(!mode) return YUU[k];
  ll L=pceil(nL/3.0*UV(k)-(double)(1<<Wh)); ll NC=N-L; if(NC<0)NC=0; ll y=k-1-NC; if(y<1) return 0; return (int)y; }

// ---------- Hall check ----------
static ll *lam; static int *hist; static int lamn;
static int capv;
static int hall(ll *slack){ // good iff sorted lam_(i)>=i
  int m=lamn; int cap=2*m+200; for(int i=0;i<=cap;i++) hist[i]=0;
  for(int i=0;i<m;i++){ ll v=lam[i]; if(v<=0) return 0; if(v>cap) v=cap; hist[v]++; }
  ll c=0, s=1LL<<40; for(int v=1;v<=cap;v++){ if(hist[v]){ c+=hist[v]; if(v-c<s) s=v-c; if(v<c) return 0; } }
  if(slack)*slack=s; return 1; }

static int bch[200000], cch[200000], tmpx[200000];
static void interleave(int *x,int L,int *out){ for(int p=0;p<L;p++) out[p]= (p%2==0)? x[L-1-p/2] : x[(p-1)/2]; }

// option: shape 0=TU (t>=1), 1=UU (t>=1), 2=UU t=0. box params klo,rhi,Dmax,thi
static int eval_opt(int shape,int j,int klo,int rhi,int Dmax,int thi,ll *slack){
  int DE = Dmax<NE?Dmax:NE; int D=Dmax; lamn=0;
  if(shape==0){
    if(j<1||j>klo||thi<1||thi>NTc-rhi) return 0;
    int xd=xTU(klo,rhi); if(xd<1) return 0;
    for(int i=0;i<j;i++) tmpx[i]=klo-j+1+i; interleave(tmpx,j,bch);
    int L=thi-1; for(int i=0;i<L;i++) tmpx[i]=NTc-rhi-thi+1+i; cch[0]=xd; interleave(tmpx,L,cch+1);
    for(int p=0;p<j-1;p++){ int a=bch[p],b=bch[p+1]; ll e=lbEv(a,b)-D; if(e<0)e=0; ll t=lbTu(a,b)-rhi-thi; if(t<0)t=0; lam[lamn++]=e+t; }
    for(int p=0;p<thi-1;p++){ lam[lamn++]=lbETT(cch[p],cch[p+1])-DE; }
    lam[lamn++]=lbETU(cch[thi-1],bch[j-1])-DE;
  } else if(shape==1){
    if(j<2||j>klo||thi<1||thi>NTc-rhi) return 0;
    int y=yUU(klo); if(y<1) return 0;
    int Lb=j-1; for(int i=0;i<j-2;i++) tmpx[i]=klo-j+1+i; tmpx[j-2]=klo; interleave(tmpx,Lb,bch);
    for(int i=0;i<thi;i++) tmpx[i]=NTc-rhi-thi+1+i; interleave(tmpx,thi,cch);
    for(int p=0;p<Lb-1;p++){ int a=bch[p],b=bch[p+1]; ll e=lbEv(a,b)-D; if(e<0)e=0; ll t=lbTu(a,b)-rhi-thi; if(t<0)t=0; lam[lamn++]=e+t; }
    lam[lamn++]=lbETU(cch[0],y)-DE;
    for(int p=0;p<thi-1;p++) lam[lamn++]=lbETT(cch[p],cch[p+1])-DE;
    lam[lamn++]=lbETU(cch[thi-1],bch[Lb-1])-DE;
  } else {
    if(j<2||j>klo) return 0;
    int y=yUU(klo); if(y<1) return 0;
    int Lb=j-1; for(int i=0;i<j-2;i++) tmpx[i]=klo-j+1+i; tmpx[j-2]=klo; interleave(tmpx,Lb,bch); bch[Lb]=y;
    for(int p=0;p<Lb;p++){ int a=bch[p],b=bch[p+1]; ll e=lbEv(a,b)-D; if(e<0)e=0; ll t=lbTu(a,b)-rhi; if(t<0)t=0; lam[lamn++]=e+t; }
  }
  return hall(slack);
}

static long nevals, nboxes, nfail; static int verbose, maxfp; static ll minslack; static int lastshape,lastj,lastt,lastfam,curfam; static int SPLITRULE=0; static int TIGHTM=1; static int TMW=32; static double RW=1.0; static int USEDIAG=1; static int USECOARSE=1; static int curpt=0; static int COARSEONLY=1;
// try a model point (shape,j,t); shape 2 = UU with t=0

// ---- coarse (grouped) evaluation: every demand value replaced by a lower bound shared by its group; sound (only lowers LBs)
static ll gv[4096]; static ll gw[4096]; static int ng;
static inline void gadd(ll v,ll w){ gv[ng]=v; gw[ng]=w; ng++; }
static int GCH=8; static int gch_env_dummy; // groups per chain-family
// chain pairs of interleave over ascending x[0..L-1] with LB function f(type,a,b)
static int ctype; static int cD,cDE,cR;  // type 0=link(U,U) 1=TT connector
static inline ll lbpair(int a,int b){ if(ctype==0){ ll e=lbEv(a,b)-cD; if(e<0)e=0; ll t=lbTu(a,b)-cR; if(t<0)t=0; return e+t; } return lbETT(a,b)-cDE; }
static void chain_groups(int *x,int L){
  // A_i = (x[L-i], x[i-1]) i=1..floor(L/2);  B_i = (x[i-1], x[L-1-i]) i=1..ceil(L/2)-1   (1-based x_i = x[i-1])
  int nA=L/2, nB=(L+1)/2-1; int ch=(nA+GCH-1)/GCH; if(ch<1)ch=1;
  for(int i1=1;i1<=nA;i1+=ch){ int i2=i1+ch-1; if(i2>nA)i2=nA; gadd(lbpair(x[L-i2],x[i1-1]), i2-i1+1); }
  ch=(nB+GCH-1)/GCH; if(ch<1)ch=1;
  for(int i1=1;i1<=nB;i1+=ch){ int i2=i1+ch-1; if(i2>nB)i2=nB; gadd(lbpair(x[i1-1],x[L-1-i2]), i2-i1+1); }
}
static inline int lastof(int *x,int L){ return x[(L+1)/2-1]; }
static int cmpg(const void*a,const void*b){ ll x=gv[*(int*)a], y=gv[*(int*)b]; return x<y?-1:x>y; }
static int ghall(void){ static int idx[4096]; for(int i=0;i<ng;i++){ if(gv[i]<=0) return 0; idx[i]=i; }
  qsort(idx,ng,sizeof(int),cmpg); ll c=0; for(int a=0;a<ng;){ int b=a; ll v=gv[idx[a]]; while(b<ng && gv[idx[b]]==v){ c+=gw[idx[b]]; b++; } if(c>v) return 0; a=b; } return 1; }
static int xa[200000], xb[200000];
static int eval_coarse(int shape,int j,int klo,int rhi,int Dmax,int thi){
  int DE = Dmax<NE?Dmax:NE; ng=0; cD=Dmax; cDE=DE;
  if(shape==0){
    if(j<1||j>klo||thi<1||thi>NTc-rhi) return 0;
    int xd=xTU(klo,rhi); if(xd<1) return 0;
    for(int i=0;i<j;i++) xa[i]=klo-j+1+i;
    int L=thi-1; for(int i=0;i<L;i++) xb[i]=NTc-rhi-thi+1+i;
    ctype=0; cR=rhi+thi; chain_groups(xa,j);
    ctype=1; if(L>0){ chain_groups(xb,L); gadd(lbETT(xd,xb[L-1])-DE,1); }
    int bl = L>0? lastof(xb,L): xd; gadd(lbETU(bl,lastof(xa,j))-DE,1);
  } else if(shape==1){
    if(j<2||j>klo||thi<1||thi>NTc-rhi) return 0;
    int y=yUU(klo); if(y<1) return 0;
    int Lb=j-1; for(int i=0;i<j-2;i++) xa[i]=klo-j+1+i; xa[j-2]=klo;
    for(int i=0;i<thi;i++) xb[i]=NTc-rhi-thi+1+i;
    ctype=0; cR=rhi+thi; chain_groups(xa,Lb);
    ctype=1; chain_groups(xb,thi);
    gadd(lbETU(xb[thi-1],y)-DE,1); gadd(lbETU(lastof(xb,thi),lastof(xa,Lb))-DE,1);
  } else {
    if(j<2||j>klo) return 0;
    int y=yUU(klo); if(y<1) return 0;
    int Lb=j-1; for(int i=0;i<j-2;i++) xa[i]=klo-j+1+i; xa[j-2]=klo;
    ctype=0; cR=rhi; chain_groups(xa,Lb);
    int a=lastof(xa,Lb); ll e=lbEv(a,y)-Dmax; if(e<0)e=0; ll t=lbTu(a,y)-rhi; if(t<0)t=0; gadd(e+t,1);
  }
  return ghall();
}
static long ncoarse; static long nfamC, nfamC_UU, nfamC_UU2, nfamC_TU;
static int tryopt(int shape,int j,int t,int klo,int rhi,int Dmax){ ll s; nevals++;
  if(USECOARSE && eval_coarse(shape,j,klo,rhi,Dmax,t)){ ncoarse++; lastshape=shape; lastj=j; lastt=t; lastfam=curfam; return 1; }
  if(USECOARSE && !curpt && COARSEONLY) return 0;
  if(eval_opt(shape,j,klo,rhi,Dmax,t,&s)){ lastshape=shape; lastj=j; lastt=t; lastfam=curfam; if(s<minslack) minslack=s; return 1;} return 0; }
static int pickc(int lo,int hi,int *c){ int nc=0; int span=hi-lo; if(lo>hi) return 0;
  if(span<=12){ for(int x=lo;x<=hi;x++) c[nc++]=x; }
  else { for(int i=0;i<=12;i++) c[nc++]=lo+(int)((ll)span*i/12); c[nc++]=lo+1; c[nc++]=lo+2; c[nc++]=hi-1; }
  return nc; }

// ---- family C ("diagonal"): single m, r in [rlo,rhi] (w=rhi-rlo), D in box; at actual r (delta=r-rlo): j=j0+delta, t=t0-delta.
// Actual bridges asc >= b+i (b=klo-j0), actual block asc >= a+i (a=NTc-rlo-t0): fixed bottoms. Model = bridges with j0 elements
// + block with the smallest size (t0-w) + w extra demands bounded below by lam_extra (see REPORT.md, Lemma D).
static int PADORIG=0, PADORIG_ENV=0; static long nUU2ev, nUU2orig, nUU2fix, nUU2lost;
static int eval_diag(int shape,int j0,int t0,int klo,int rlo,int rhi,int Dmax){
  int w=rhi-rlo; int DE = Dmax<NE?Dmax:NE; lamn=0; int tpen=rlo+t0; // T-link penalty r+t = rlo+t0 constant
  int b=klo-j0, a=NTc-rlo-t0;
  #define LINK(x,y) ({ ll _e=lbEv(x,y)-Dmax; if(_e<0)_e=0; ll _t=lbTu(x,y)-tpen; if(_t<0)_t=0; _e+_t; })
  if(shape==0){
    if(j0<1||j0>klo||t0>NTc-rlo||t0-w<2) return 0;
    int xd=xTU(klo,rhi); if(xd<1) return 0;
    for(int i=0;i<j0;i++) tmpx[i]=b+1+i; interleave(tmpx,j0,bch);
    int L=t0-w-1; for(int i=0;i<L;i++) tmpx[i]=a+1+i; cch[0]=xd; interleave(tmpx,L,cch+1);
    for(int p=0;p<j0-1;p++) lam[lamn++]=LINK(bch[p],bch[p+1]);
    for(int p=0;p<L;p++) lam[lamn++]=lbETT(cch[p],cch[p+1])-DE;      // includes (tau_def,H1)
    lam[lamn++]=lbETU(cch[L],bch[j0-1])-DE;                           // pad
    int cb=j0/2; if(cb<1)cb=1; int u1=b+cb, u2=b+cb+1; if(u2>N)u2=N; if(u1>N)u1=N; if(u1==u2&&u1>1)u1--;
    int ct=L/2; if(ct<1)ct=1; ll xb=LINK(u1,u2); ll xt=lbETT(a+ct,a+ct+1)-DE; ll xe= xb<xt?xb:xt;
    for(int i=0;i<w;i++) lam[lamn++]=xe;
  } else {
    if(j0<2||j0>klo||t0>NTc-rlo||t0-w<1) return 0;
    int y=yUU(klo); if(y<1) return 0;
    int Lb=j0-1; for(int i=0;i<j0-2;i++) tmpx[i]=b+1+i; tmpx[j0-2]=klo; interleave(tmpx,Lb,bch);
    int L=t0-w; for(int i=0;i<L;i++) tmpx[i]=a+1+i; interleave(tmpx,L,cch);
    for(int p=0;p<Lb-1;p++) lam[lamn++]=LINK(bch[p],bch[p+1]);
    lam[lamn++]=lbETU(cch[0],y)-DE;
    for(int p=0;p<L-1;p++) lam[lamn++]=lbETT(cch[p],cch[p+1])-DE;
    int padb=bch[Lb-1];
    if(!PADORIG && j0==2 && w>=1) padb=b+1;   // P4 fix: actual last bridge f only has rank >= b+1 when delta>=1
    lam[lamn++]=lbETU(cch[L-1],padb)-DE;
    int cb=Lb/2; if(cb<1)cb=1; int u1=b+cb, u2=b+cb+1; if(u2>N)u2=N; if(u1>N)u1=N; if(u1==u2&&u1>1)u1--;
    int ct=L/2; if(ct<1)ct=1; int t1=a+ct, t2=a+ct+1; if(t2>NTc) t2=NTc; if(t1==t2&&t1>1)t1--;
    ll xb=LINK(u1,u2); ll xt=lbETT(t1,t2)-DE; ll xe= xb<xt?xb:xt;
    for(int i=0;i<w;i++) lam[lamn++]=xe;
  }
  #undef LINK
  return hall(NULL);
}

static int eval_diag_coarse(int shape,int j0,int t0,int klo,int rlo,int rhi,int Dmax){
  int w=rhi-rlo; int DE = Dmax<NE?Dmax:NE; ng=0; cD=Dmax; cDE=DE; cR=rlo+t0;
  int b=klo-j0, a=NTc-rlo-t0;
  if(shape==0){
    if(j0<1||j0>klo||t0>NTc-rlo||t0-w<2) return 0;
    int xd=xTU(klo,rhi); if(xd<1) return 0;
    for(int i=0;i<j0;i++) xa[i]=b+1+i;
    int L=t0-w-1; for(int i=0;i<L;i++) xb[i]=a+1+i;
    ctype=0; chain_groups(xa,j0);
    ctype=1; chain_groups(xb,L); gadd(lbETT(xd,xb[L-1])-DE,1);
    gadd(lbETU(lastof(xb,L),lastof(xa,j0))-DE,1);
    int cb=j0/2; if(cb<1)cb=1; int u1=b+cb, u2=b+cb+1; if(u2>N)u2=N; if(u1>N)u1=N; if(u1==u2&&u1>1)u1--;
    int ct=L/2; if(ct<1)ct=1; ctype=0; ll xbv=lbpair(u1,u2); ll xt=lbETT(a+ct,a+ct+1)-DE; gadd(xbv<xt?xbv:xt,w);
  } else {
    if(j0<2||j0>klo||t0>NTc-rlo||t0-w<1) return 0;
    int y=yUU(klo); if(y<1) return 0;
    int Lb=j0-1; for(int i=0;i<j0-2;i++) xa[i]=b+1+i; xa[j0-2]=klo;
    int L=t0-w; for(int i=0;i<L;i++) xb[i]=a+1+i;
    ctype=0; chain_groups(xa,Lb); ctype=1; chain_groups(xb,L);
    int padb=lastof(xa,Lb);
    if(!PADORIG && j0==2 && w>=1) padb=b+1;   // P4 fix (coarse path)
    gadd(lbETU(xb[L-1],y)-DE,1); gadd(lbETU(lastof(xb,L),padb)-DE,1);
    int cb=Lb/2; if(cb<1)cb=1; int u1=b+cb, u2=b+cb+1; if(u2>N)u2=N; if(u1>N)u1=N; if(u1==u2&&u1>1)u1--;
    int ct=L/2; if(ct<1)ct=1; int t1=a+ct, t2=a+ct+1; if(t2>NTc) t2=NTc; if(t1==t2&&t1>1)t1--;
    ctype=0; ll xbv=lbpair(u1,u2); ll xt=lbETT(t1,t2)-DE; gadd(xbv<xt?xbv:xt,w);
  }
  return ghall();
}
static int trydiag(int shape,int j0,int t0,int klo,int rlo,int rhi,int Dmax){ nevals++;
  if(USECOARSE && shape==1 && j0==2 && rhi>rlo){ // P4 instrumentation: original vs fixed pad on the affected case
    int sv=PADORIG; PADORIG=1; int o=eval_diag_coarse(shape,j0,t0,klo,rlo,rhi,Dmax); PADORIG=0; int f=eval_diag_coarse(shape,j0,t0,klo,rlo,rhi,Dmax); PADORIG=sv;
    nUU2ev++; if(o) nUU2orig++; if(f) nUU2fix++; if(o&&!f) nUU2lost++; }
  if(USECOARSE && eval_diag_coarse(shape,j0,t0,klo,rlo,rhi,Dmax)){ ncoarse++; lastshape=shape; lastj=j0; lastt=t0; lastfam=2; return 1;}
  if(USECOARSE && !curpt && COARSEONLY) return 0;
  if(eval_diag(shape,j0,t0,klo,rlo,rhi,Dmax)){ lastshape=shape; lastj=j0; lastt=t0; lastfam=2; return 1;} return 0; }
static int box_ok(int klo,int Dmax,int rlo,int rhi,int mlo,int mhi, int exhaustive){
  int single=(mlo==mhi); int c[64], nc;
  // family A: fixed j, t varies in [mlo+1-j, mhi+1-j]; model at t_hi. TU needs t_lo>=1 (>=2 if a range), UU needs t_lo>=1.
  // family B: fixed t, j varies in [mlo+1-t, mhi+1-t]; model at j_hi. TU needs j_lo>=1, UU (t>=1 or t=0) needs j_lo>=2.
  for(int shape=0;shape<3;shape++){
    if(shape<2){ curfam=0;
      int tl = (shape==0 && !single)?2:1;
      int jmin=mhi+1-(NTc-rhi); int jl=(shape==0)?1:2; if(jmin<jl) jmin=jl; int jmax=mlo+1-tl; if(jmax>klo) jmax=klo;
      if(exhaustive){ for(int j=jmax;j>=jmin;j--) if(tryopt(shape,j,mhi+1-j,klo,rhi,Dmax)) return 1; }
      else { nc=pickc(jmin,jmax,c); for(int i=0;i<nc;i++) if(tryopt(shape,c[i],mhi+1-c[i],klo,rhi,Dmax)) return 1; }
    }
    if(single && shape<2) continue; // family B coincides with A for a single m (except t=0)
    { curfam=1; int t0 = (shape==2)?0:1; int tmin=mhi+1-klo; if(tmin<t0) tmin=t0; int jl=(shape==0)?1:2; int tmax=mlo+1-jl; if(tmax>NTc-rhi) tmax=NTc-rhi;
      if(shape==2){ tmin=0; tmax=0; if(mhi+1>klo || mlo+1<2) continue; }
      if(exhaustive){ for(int t=tmin;t<=tmax;t++) if(tryopt(shape,mhi+1-t,t,klo,rhi,Dmax)) return 1; }
      else { nc=pickc(tmin,tmax,c); for(int i=0;i<nc;i++) if(tryopt(shape,mhi+1-c[i],c[i],klo,rhi,Dmax)) return 1; }
    }
  }
  if(single && rhi>rlo && USEDIAG){ int m=mlo, w=rhi-rlo;
    for(int shape=0;shape<2;shape++){
      int jl=(shape==0)?1:2; int tl=(shape==0)?w+2:w+1;
      int jmin=m+1-(NTc-rlo); if(jmin<jl) jmin=jl; int jmax=m+1-tl; if(jmax>klo) jmax=klo;
      if(exhaustive){ for(int j=jmax;j>=jmin;j--) if(trydiag(shape,j,m+1-j,klo,rlo,rhi,Dmax)) return 1; }
      else { nc=pickc(jmin,jmax,c); for(int i=0;i<nc;i++) if(trydiag(shape,c[i],m+1-c[i],klo,rlo,rhi,Dmax)) return 1; }
    } }
  return 0;
}
// box in (D,r,m) (and n'-range [n1,n2] in P mode): D=#deletions from E u S, r=#deleted T, k=D+r+1<=N(n')
static int DELTA=1;
static void setbox(int n1,int n2){ // P mode: globals for an n'-range (conservative over n' in [n1,n2])
  if(!mode) return;
  static int cn2=-1, cW, cW2; if(n2!=cn2){ cn2=n2; cW=Wof(n2); cW2=W2of(n2); }
  N=(int)cntUn(n2); NThi=(n2+3)/6; NT=NThi; NTc=(n1+3)/6; NE=n2/2-n2/6; Mq=n2/6; nL=n1; Wh=cW; W2=cW2;
  shU=N-N_b; eE=(2.0/3.0)*(double)(1<<W2); eEv=0.5*(double)(1<<W2); eT=0.5*(double)(1<<W2); }
static void cover(int Dlo,int Dhi,int rlo,int rhi,int mlo,int mhi,int n1,int n2){
  setbox(n1,n2);
  if(rhi>NT) rhi=NT; if(Dhi>N-1-rlo) Dhi=N-1-rlo; if(rhi>N-1-Dlo) rhi=N-1-Dlo; if(mhi>Mq) mhi=Mq;
  if(rlo>rhi||Dlo>Dhi||mlo>mhi) return;
  nboxes++;
  int klo=Dlo+rlo+1;
  int pt=(Dlo==Dhi&&rlo==rhi&&mlo==mhi); curpt=pt&&(n1==n2);
  if(box_ok(klo,Dhi,rlo,rhi,mlo,mhi,0)){ if(lastfam==2){ nfamC++; if(lastshape==1){ nfamC_UU++; if(lastj==2) nfamC_UU2++; } else nfamC_TU++; } if(verbose) printf("BOXD %d %d %d %d %d %d %d %d %d %d %d %d\n",Dlo,Dhi,rlo,rhi,mlo,mhi,lastshape,lastj,lastt,lastfam,n1,n2); return;}
  if(pt && n1<n2){ int nm=(n1+n2)/2; cover(Dlo,Dhi,rlo,rhi,mlo,mhi,n1,nm); cover(Dlo,Dhi,rlo,rhi,mlo,mhi,nm+1,n2); return; }
  if(pt){ if(box_ok(klo,Dhi,rlo,rhi,mlo,mhi,1)){ if(verbose) printf("BOXD %d %d %d %d %d %d %d %d %d %d %d %d\n",Dlo,Dhi,rlo,rhi,mlo,mhi,lastshape,lastj,lastt,lastfam,n1,n2); return;}
    nfail++; if(nfail<=maxfp) printf("  FAILPT n=%d k=%d r=%d m=%d (D=%d)\n",n1,klo,rlo,mlo,Dlo); return; }
  double fD=(double)(Dhi-Dlo)/N, fr=RW*(double)(rhi-rlo)/(NT+1), fm=(double)(mhi-mlo)/(Mq>0?Mq:1), fn=(double)(n2-n1)/DELTA;
  if(TIGHTM && mhi>mlo && mhi-mlo<=TMW && (NTc-rhi)+klo-(mhi+1)<0){ int mm=(mlo+mhi)/2; cover(Dlo,Dhi,rlo,rhi,mlo,mm,n1,n2); cover(Dlo,Dhi,rlo,rhi,mm+1,mhi,n1,n2); return; }
  if(n2>n1 && fn>=fD && fn>=fr && fn>=fm){ int nm=(n1+n2)/2; cover(Dlo,Dhi,rlo,rhi,mlo,mhi,n1,nm); cover(Dlo,Dhi,rlo,rhi,mlo,mhi,nm+1,n2); }
  else if(fm>=fD && fm>=fr){ int mm=(mlo+mhi)/2; cover(Dlo,Dhi,rlo,rhi,mlo,mm,n1,n2); cover(Dlo,Dhi,rlo,rhi,mm+1,mhi,n1,n2); }
  else if(fD>=fr){ int km=(Dlo+Dhi)/2; cover(Dlo,km,rlo,rhi,mlo,mhi,n1,n2); cover(km+1,Dhi,rlo,rhi,mlo,mhi,n1,n2); }
  else { int rm=(rlo+rhi)/2; cover(Dlo,Dhi,rlo,rm,mlo,mhi,n1,n2); cover(Dlo,Dhi,rm+1,rhi,mlo,mhi,n1,n2); }
}

int main(int argc,char**argv){
  if(argc<4){fprintf(stderr,"usage\n");return 1;}
  mode = (argv[1][0]=='P'); int nlo=atoi(argv[2]), nhi=atoi(argv[3]); verbose=argc>4?atoi(argv[4]):0; if(getenv("SPLIT1")) SPLITRULE=1; if(getenv("NOCOARSE")) USECOARSE=0; if(getenv("NODIAG")) USEDIAG=0; if(getenv("NOTIGHTM")) TIGHTM=0; if(getenv("TMW")) TMW=atoi(getenv("TMW")); if(getenv("RW")) RW=atof(getenv("RW")); if(getenv("GCH")) GCH=atoi(getenv("GCH")); if(getenv("EXACTFB")) COARSEONLY=0; if(getenv("ORIGPAD")) PADORIG=PADORIG_ENV=1; maxfp=argc>5?atoi(argv[5]):20;
  NMAXG=nhi+10; initP5();
  spf=calloc(NMAXG+1,sizeof(int)); for(int i=2;i<=NMAXG;i++) if(!spf[i]) for(int j=i;j<=NMAXG;j+=i) if(!spf[j]) spf[j]=i;
  rhoAll=malloc(sizeof(double)*(NMAXG+1)); for(int x=1;x<=NMAXG;x++){ int P[16]; int w=primes5(x,P); // ascending primes
      for(int a=0;a<w;a++) for(int b=a+1;b<w;b++) if(P[b]<P[a]){int t=P[a];P[a]=P[b];P[b]=t;}
      double r=1; for(int i=0;i<w;i++) r*=(1.0-1.0/P[i]); rhoAll[x]=r; }
  uval=malloc(sizeof(int)*(NMAXG/3+10)); tval=malloc(sizeof(int)*(NMAXG/6+10)); urho=malloc(sizeof(double)*(NMAXG/3+10)); trho=malloc(sizeof(double)*(NMAXG/6+10));
  lam=malloc(sizeof(ll)*(NMAXG/3+100)); hist=malloc(sizeof(int)*(NMAXG+1000));
  int first=1;
  if(argc>8 && !strcmp(argv[4],"probediag")){ n=nlo; setup_lists(); N_b=N; NT_b=NT; shU=0; NTc=NT; NThi=NT; nL=n; Wh=W1; rminU=urho[1]; rminT=trho[1];
    eE=(2.0/3.0)*(double)(1<<W2); eEv=0.5*(double)(1<<W2); eT=0.5*(double)(1<<W2);
    int D=atoi(argv[5]), rl=atoi(argv[6]), rh=atoi(argv[7]), m=atoi(argv[8]); int klo=D+rl+1; int ok=0;
    for(int shape=0;shape<2&&!ok;shape++) for(int j=1;j<=m;j++) if(eval_diag(shape,j,m+1-j,klo,rl,rh,D)){ printf("diag ok shape=%d j0=%d\n",shape,j); ok=1; break; }
    if(!ok) printf("diag fail\n"); return 0; }
  if(argc>7 && !strcmp(argv[4],"probe")){ n=nlo; setup_lists(); if(!mode) build_tables(); N_b=N; NT_b=NT; shU=0; NTc=NT; NThi=NT; nL=n; Wh=W1; rminU=urho[1]; rminT=trho[1];
    eE=(2.0/3.0)*(double)(1<<W2); eEv=0.5*(double)(1<<W2); eT=0.5*(double)(1<<W2);
    int D=atoi(argv[5]), r=atoi(argv[6]), m=atoi(argv[7]); int k=D+r+1;
    for(int shape=0;shape<3;shape++){ ll best=-(1LL<<40); int bj=-1; for(int j=1;j<=m+1;j++){ ll s; if(shape==2&&j!=m+1) continue; if(eval_opt(shape,j,k,r,D,m+1-j,&s)){ if(s>best){best=s;bj=j;} } }
      printf("n=%d k=%d D=%d r=%d m=%d shape=%d best_slack=%lld j=%d\n",n,k,D,r,m,shape,best,bj); }
    return 0; }
  if(getenv("DELTA")) DELTA=atoi(getenv("DELTA")); if(DELTA<1) DELTA=1; if(!mode) DELTA=1;
  for(int nn=nlo;nn<=nhi;nn+=DELTA){
    clock_t c0=clock(); int n2=nn+DELTA-1; if(n2>nhi) n2=nhi;
    if(mode==0){ n=nn; setup_lists(); build_tables(); N_b=N; NT_b=NT; shU=0; NTc=NT; NThi=NT; nL=n; Wh=W1;
      eE=(2.0/3.0)*(double)(1<<W2); eEv=0.5*(double)(1<<W2); eT=0.5*(double)(1<<W2); }
    else { if(first){ n=nn; setup_lists(); first=0; } else { for(int x=n+1;x<=nn;x++) add_n(x); }
      N_b=N; NT_b=NT; rminU=urho[1]; rminT=trho[1];
      for(int x=nn+1;x<=n2;x++){ int r=x%6; if((r==1||r==5)&&rhoAll[x]<rminU) rminU=rhoAll[x]; if(r==3&&rhoAll[x]<rminT) rminT=rhoAll[x]; } }
    nevals=nboxes=nfail=ncoarse=0; nfamC=nfamC_UU=nfamC_UU2=nfamC_TU=0; nUU2ev=nUU2orig=nUU2fix=nUU2lost=0; minslack=1LL<<40;
    if(mode==0) cover(0,N-1,0,NT,1,Mq,nn,nn);
    else { setbox(n2,n2); int Nh=N, NTh=NT, Mh=Mq; cover(0,Nh-1,0,NTh,1,Mh,nn,n2); setbox(nn,nn); }
    printf("%d %d N=%d NT=%d q=%d %s nfail=%ld boxes=%ld coarse=%ld evals=%ld W2=%d famC=%ld famC_TU=%ld famC_UU=%ld famC_UU_j2=%ld uu2ev=%ld uu2orig=%ld uu2fix=%ld uu2lost=%ld t=%.2f\n",nn,n2,N,NT,Mq,nfail?"FAIL":"PASS",nfail,nboxes,ncoarse,nevals,W2,nfamC,nfamC_TU,nfamC_UU,nfamC_UU2,nUU2ev,nUU2orig,nUU2fix,nUU2lost,(double)(clock()-c0)/CLOCKS_PER_SEC);
    fflush(stdout);
  }
  return 0;
}
