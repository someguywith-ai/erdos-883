// O4: "monotone pipeline" (M-pipeline) for Erdos #883 finite n, ALL parameters.
// Differences from agents/s3/pipe_k.c (T3 pipeline):
//  * every demand LB is an INDEX-MONOTONE function of the global rank indices of its two endpoints
//    (units / T each in the fixed total order (rho float, value)):
//      LBev(i,j) = max( floor(n/2 rho_i rho_j - G(i)G(j)), ENV_ev(i,j) )  where G(i)=max_{a>=i} 2^omega(u_a) (suffix max)
//      and ENV(i,j)=min{ gamma(u_a,u_b): a>=i, b>=j, a!=b } (exact suffix-min envelope, only for n<=EXN).
//    Same for the T-link term (pool nT) and T-connectors (pool nE, error 2 G G).  Hence (R1 domination with indices)
//    the list of ANY A with parameters (k,r) dominates the model list, and the reductions of REPORT.md hold.
//  * m = q only (Theorem M1: m=q dominates every m>=2 for Lemma G + defect), plus m=1 checked directly.
//  * every (k,r) with kmin<=k<=N, 0<=r<=min(k-1,nT) covered by adaptive BOXES [k1,k2]x[r1,r2] with a pessimistic list
//    (bridge indices at k1, D=k2-1-r1, T-block indices at r2, T-link penalty r2+t)  (Theorem M2).
//  * defect: pipeline's TU-else-UU check made pessimistic over r-intervals (Dmax, candidate T among Tord[0..nT-r2-1]).
// usage: mono lo hi stride offset outfile [EXN]
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <math.h>
#include <stdint.h>
typedef long long ll;
#define EXTRA 3
static int NMAX = 360000, EXN = 3000; static long long DS=0; static long long XG=0, nchkviol=0, nchk=0; static long long SCAP=0; // SCAP>0: report true slack up to SCAP (else slack is clipped at 0)
static int *spf; static uint32_t (*PS)[7]; static unsigned char *OM; static double *RHO;
static int *gU,*gT; static int gNU,gNT;
static int cmp_rho(const void*a,const void*b){int x=*(int*)a,y=*(int*)b; if(RHO[x]<RHO[y])return -1; if(RHO[x]>RHO[y])return 1; return x<y?-1:(x>y);}
static void init(){
  spf=calloc(NMAX+1,sizeof(int)); PS=calloc(NMAX+1,sizeof(*PS)); OM=calloc(NMAX+1,1); RHO=malloc((NMAX+1)*sizeof(double));
  for(int i=2;i<=NMAX;i++) if(!spf[i]) for(int j=i;j<=NMAX;j+=i) if(!spf[j]) spf[j]=i;
  RHO[0]=0;
  for(int x=1;x<=NMAX;x++){ int c=x; while(c%2==0)c/=2; while(c%3==0)c/=3; double r=1.0; int cnt=0;
    while(c>1){ int p=spf[c]; PS[x][cnt++]=p; r*=(1.0-1.0/(double)p); while(c%p==0)c/=p; } OM[x]=cnt; RHO[x]=r; }
  gU=malloc(NMAX*sizeof(int)); gT=malloc(NMAX*sizeof(int)); gNU=gNT=0;
  for(int x=1;x<=NMAX;x++){ if(x%2==1&&x%3!=0) gU[gNU++]=x; if(x%6==3) gT[gNT++]=x; }
  qsort(gU,gNU,sizeof(int),cmp_rho); qsort(gT,gNT,sizeof(int),cmp_rho);
}
static inline ll EN(ll N){return (N+4)/6+(N+2)/6;}
static inline ll TN(ll N){return (N/3+1)/2;}
static ll g_n; static int g_kind; static int g_pr[16]; static int g_np;
static ll grec(int i, ll D, int sign){
  if(i==g_np){ ll v; if(g_kind==0) v=g_n/(2*D); else if(g_kind==1) v=EN(g_n/D); else v=TN(g_n/D); return sign*v; }
  ll s=grec(i+1,D,sign); if(D*g_pr[i]<=g_n) s+=grec(i+1,D*g_pr[i],-sign); return s; }
static ll gam(int kind,int a,int b){ g_np=0; for(int i=0;i<OM[a];i++) g_pr[g_np++]=PS[a][i];
  for(int i=0;i<OM[b];i++){ int p=PS[b][i],d=0; for(int j=0;j<OM[a];j++) if((int)PS[a][j]==p) d=1; if(!d) g_pr[g_np++]=p; }
  g_kind=kind; return grec(0,1,1); }
static int gcdi(int a,int b){ while(b){int t=a%b;a=b;b=t;} return a; }
// ---- per-n context ----
static ll n,q,N,nT,nE; static int *U,*T; static double *RU,*RT; static double *GU,*GT; // GU suffix max of 2^omega
static int *Mev=0,*MTt=0,*ME=0; static int envon=0;
static void mk(){
  static int alloc=0; if(!alloc){ U=malloc(NMAX*sizeof(int)); T=malloc(NMAX*sizeof(int)); RU=malloc(NMAX*8); RT=malloc(NMAX*8); GU=malloc(NMAX*8); GT=malloc(NMAX*8); alloc=1; }
  N=0; nT=0; for(int i=0;i<gNU;i++) if(gU[i]<=n){ U[N]=gU[i]; RU[N]=RHO[gU[i]]; N++; }
  for(int i=0;i<gNT;i++) if(gT[i]<=n){ T[nT]=gT[i]; RT[nT]=RHO[gT[i]]; nT++; }
  q=n/6; nE=EN(n);
  double g=0; for(ll i=N-1;i>=0;i--){ double v=ldexp(1.0,OM[U[i]]); if(v>g) g=v; GU[i]=g; }
  g=0; for(ll i=nT-1;i>=0;i--){ double v=ldexp(1.0,OM[T[i]]); if(v>g) g=v; GT[i]=g; }
  envon = (n<=EXN);
  if(envon){ free(Mev); free(MTt); free(ME); Mev=malloc(sizeof(int)*N*N); MTt=malloc(sizeof(int)*N*N); ME=malloc(sizeof(int)*nT*nT); g_n=n;
    const int INF=1<<30;
    for(ll i=N-1;i>=0;i--) for(ll j=N-1;j>=0;j--){ int a=INF,b=INF; if(i!=j){ a=(int)gam(0,U[i],U[j]); b=(int)gam(2,U[i],U[j]); }
        if(i+1<N){ if(Mev[(i+1)*N+j]<a)a=Mev[(i+1)*N+j]; if(MTt[(i+1)*N+j]<b)b=MTt[(i+1)*N+j]; }
        if(j+1<N){ if(Mev[i*N+j+1]<a)a=Mev[i*N+j+1]; if(MTt[i*N+j+1]<b)b=MTt[i*N+j+1]; }
        Mev[i*N+j]=a; MTt[i*N+j]=b; }
    for(ll i=nT-1;i>=0;i--) for(ll j=nT-1;j>=0;j--){ int a=INF; if(i!=j) a=(int)gam(1,T[i],T[j]);
        if(i+1<nT&&ME[(i+1)*nT+j]<a)a=ME[(i+1)*nT+j]; if(j+1<nT&&ME[i*nT+j+1]<a)a=ME[i*nT+j+1]; ME[i*nT+j]=a; }
  }
}
#define SAFE 1e-6
static inline ll fl(double x){ x-=SAFE; return x<0?0:(ll)floor(x); }
// monotone lower bounds on #evens / #T (3 mod 6) coprime to u_i u_j, and #E coprime to t_i t_j
static inline ll lbev(ll i,ll j){ ll v=fl((double)n*0.5*RU[i]*RU[j]-GU[i]*GU[j]); if(envon){ ll e=Mev[i*N+j]; if(e>v)v=e; } return v; }
static inline ll lbtt(ll i,ll j){ ll v=fl((double)nT*RU[i]*RU[j]-GU[i]*GU[j]); if(envon){ ll e=MTt[i*N+j]; if(e>v)v=e; } return v; }
static inline ll lbE(ll i,ll j){ ll v=fl((double)nE*RT[i]*RT[j]-2.0*GT[i]*GT[j]); if(envon){ ll e=ME[i*nT+j]; if(e>v)v=e; } return v; }
static inline ll seqidx(ll i,ll m){ return (i&1)? (i-1)/2 : m-1-i/2; }
// ---- Lemma G on pessimistic box list. returns min_s(LB_(s)-s)-EXTRA (>=0 pass), or -BIG if infeasible
static unsigned *hist; static ll histcap=0; static ll nG=0;
#define NEG (-(1LL<<50))
static ll lemmaG(ll k1,ll k2,ll r1,ll r2,ll j,ll t){
  if(j<1||j>k1||t<0||t>nT-r2) return NEG;
  nG++;
  ll D=k2-1-r1; if(D<0)D=0; ll DE=D<nE?D:nE; ll pen=r2+t;
  ll ndem=(j-1)+(t>=2?t-1:0); if(ndem==0) return 1LL<<40;
  ll cap=ndem+EXTRA+SCAP+XG; if(cap+1>histcap){ histcap=2*cap+16; hist=realloc(hist,histcap*sizeof(unsigned)); memset(hist,0,histcap*sizeof(unsigned)); }
  ll lo=cap,hi=-1;
  if(j>=2){ ll off=k1-j; for(ll i=0;i<j-1;i++){ ll a=off+seqidx(i,j), b=off+seqidx(i+1,j);
      ll x=lbev(a,b)-D; if(x<0)x=0; ll y=lbtt(a,b)-pen; if(y<0)y=0; ll v=x+y; if(v<cap){ hist[v]++; if(v<lo)lo=v; if(v>hi)hi=v; } } }
  if(t>=2){ ll off=nT-r2-t; for(ll i=0;i<t-1;i++){ ll a=off+seqidx(i,t), b=off+seqidx(i+1,t);
      ll x=lbE(a,b)-DE; if(x<0)x=0; if(x<cap){ hist[x]++; if(x<lo)lo=x; if(x>hi)hi=x; } } }
  ll cum=0, mn=cap-ndem; for(ll v=lo;v<=hi;v++) if(hist[v]){ cum+=hist[v]; if(v-cum<mn) mn=v-cum; hist[v]=0; }
  return mn-EXTRA-XG;
}
// ---- defect (pipeline semantics, pessimistic over r in [r1,r2]) ----
static int defect_box(ll k,ll r1,ll r2,int tpos,int jj){
  ll D=k-1-r1; ll DE=D<nE?D:nE; ll TA=nT-r2; // candidates Tord[0..TA-1] lie in T_A(r) for every r<=r2
  if(k<2) return 0;
  if(tpos && TA<=0 && r1<nT) return 0; // some r in box has T_A nonempty but no common candidate
  int ustar=U[k-1], u2=U[k-2];
  if(tpos&&TA>0){ ll lk=gam(0,ustar,u2)-D; if(lk>=EXTRA){ int tried=0;
      for(ll ti=TA-1;ti>=0&&tried<60;ti--){ int tau=T[ti]; if(gcdi(ustar,tau)==1){ tried++; if(gam(1,ustar,tau)-DE>=EXTRA) return 1; } } } }
  if(jj<2) return 0;
  for(ll ai=0;ai<40&&ai<k;ai++){ int a_=U[k-1-ai]; int nc=0;
    for(ll ui=0;ui<k&&nc<40;ui++){ int up=U[k-1-ui]; if(gcdi(up,a_)!=1) continue; nc++;
      int w=-1; if(jj>=3){ for(ll x=0;x<6&&x<k;x++){ int v=U[k-1-x]; if(v!=a_&&v!=up){w=v;break;} } }
      int ok=1; if(w>=0) ok=(gam(0,a_,w)-D>=EXTRA)&&(gam(0,up,w)-D>=EXTRA);
      if(ok&&tpos&&TA>0){ int c1=-1,cnt=0; for(ll ti=TA-1;ti>=0&&cnt<80;ti--,cnt++){ int tau=T[ti]; if(gcdi(up,tau)==1&&gam(1,up,tau)-DE>=EXTRA){c1=tau;break;} }
        ok=(c1>=0); if(ok&&w>=0){ int c2=0; cnt=0; for(ll ti=TA-1;ti>=0&&cnt<80;ti--,cnt++){ int tau=T[ti]; if(tau!=c1&&gcdi(w,tau)==1&&gam(1,w,tau)-DE>=EXTRA){c2=1;break;} } ok=c2; } }
      if(ok) return 2; } }
  return 0;
}
// recursive: does defect(tpos,jj) hold for every r in [r1,r2]?  (tpos=1,jj=1 means TU only)
static ll nfailD=0;
static int defect_rec(ll k,ll r1,ll r2,int tpos,int jj){
  if(defect_box(k,r1,r2,tpos,jj)) return 1;
  if(r1==r2) return 0;
  ll rm=(r1+r2)/2; return defect_rec(k,r1,rm,tpos,jj)&&defect_rec(k,rm+1,r2,tpos,jj);
}
// per-k cached flags over all r: code c: 0=(1,3) 1=(0,3) 2=(1,2) 3=(1,1)TU
static signed char *flg; static ll flgcap=0;
static int flag(ll k,int c){ signed char *f=&flg[k*4+c]; if(*f<0){ ll top=k-1<nT?k-1:nT; int tp=(c==1)?0:1, jj=(c==2)?2:(c==3)?1:3; *f=defect_rec(k,0,top,tp,jj); } return *f; }
static int defect_ok_box(ll k1,ll k2,ll r1,ll r2,ll j,ll t){
  int c = (t>=1)? (j>=3?0:(j==2?2:3)) : 1; if(t==0 && j<3) return 0; // t=0 => j=q+1>=3 when q>=2
  int tp=(c==1)?0:1, jj=(c==2)?2:(c==3)?1:3;
  for(ll k=k1;k<=k2;k++){ if(flag(k,c)) continue; ll rr2=r2<k-1?r2:k-1; if(rr2<r1) continue; if(!defect_rec(k,r1,rr2,tp,jj)) return 0; }
  return 1;
}
// ---- box recursion for m=q ----
static ll nbox=0,nfail=0,minsl=1LL<<60; static char failstr[512]; static int SPLITLIM=0;
static int try_box(ll k1,ll k2,ll r1,ll r2,int full){
  ll jlo=q+1-(nT-r2); if(jlo<1)jlo=1; ll jhi=k1<q+1?k1:q+1; if(jlo>jhi) return 0;
  ll c0[16]; int n0=0; c0[n0++]=jhi; c0[n0++]=jlo; for(int i=1;i<8;i++) c0[n0++]=jlo+(jhi-jlo)*i/8;
  ll c[16]; int nc=0; for(int x=0;x<n0;x++){ int d=0; for(int y=0;y<nc;y++) if(c[y]==c0[x]) d=1; if(!d) c[nc++]=c0[x]; }
  for(int x=0;x<nc;x++){ ll j=c[x],t=q+1-j; ll s=lemmaG(k1,k2,r1,r2,j,t); if(s>=0 && defect_ok_box(k1,k2,r1,r2,j,t)){ if(s<minsl)minsl=s; return 1; } }
  if(full){ for(ll j=jhi;j>=jlo;j--){ ll t=q+1-j; ll s=lemmaG(k1,k2,r1,r2,j,t); if(s>=0&&defect_ok_box(k1,k2,r1,r2,j,t)){ if(s<minsl)minsl=s; return 1; } } }
  return 0;
}
static int INSTRIP=0;
static void solve(ll k1,ll k2,ll r1,ll r2){
  if(r2>k2-1) r2=k2-1; if(DS>0&&!INSTRIP&&r2>k2-2-DS) r2=k2-2-DS; if(r2>nT) r2=nT; if(r1>r2) return;
  nbox++;
  int pt=(k1==k2&&r1==r2);
  if(try_box(k1,k2,r1,r2,pt)) return;
  if(pt){ nfail++; if(strlen(failstr)<400) sprintf(failstr+strlen(failstr),"(%lld,%lld)",k1,r1); return; }
  if(k2-k1>=r2-r1){ ll km=(k1+k2)/2; solve(k1,km,r1,r2); solve(km+1,k2,r1,r2); }
  else { ll rm=(r1+r2)/2; solve(k1,k2,r1,rm); solve(k1,k2,rm+1,r2); }
}

// ---- strip D=k-1-r <= DS: CHAIN arrangement (pairs (i,i+1) in index order), boxes in (k,D) ----
// strategy at point (k,D): bridges = U[a..k-1] chained, block = T[b..nT-r-1] chained, a+b = e1 = D1+nT-q.
// superlist over box: bridges up to k2-1, T chain up to nT-k1+D2; penalties D2, DE2, pen=nT-b.  Every point list is a
// sub-list (same values or larger) of the superlist; then drop lowest elements (M0, chain version) to j'+t'=m+1.
static ll nstrip=0, nstripfall=0;
static ll chainG(ll k1,ll k2,ll D1,ll D2,ll a,ll b){
  ll pen=nT-b, DE=D2<nE?D2:nE; ll topT=nT-k1+D2; if(topT>nT-1) topT=nT-1;
  ll nb=(k2-1-a), nt=(topT-b); if(nb<0)nb=0; if(nt<0)nt=0; ll ndem=nb+nt; if(ndem==0) return 1LL<<40;
  nG++;
  ll cap=ndem+EXTRA+SCAP+XG; if(cap+1>histcap){ histcap=2*cap+16; hist=realloc(hist,histcap*sizeof(unsigned)); memset(hist,0,histcap*sizeof(unsigned)); }
  ll lo=cap,hi=-1;
  for(ll i=a;i<k2-1;i++){ ll x=lbev(i,i+1)-D2; if(x<0)x=0; ll y=lbtt(i,i+1)-pen; if(y<0)y=0; ll v=x+y; if(v<cap){ hist[v]++; if(v<lo)lo=v; if(v>hi)hi=v; } }
  for(ll i=b;i<topT;i++){ ll x=lbE(i,i+1)-DE; if(x<0)x=0; if(x<cap){ hist[x]++; if(x<lo)lo=x; if(x>hi)hi=x; } }
  ll cum=0, mn=cap-ndem; for(ll v=lo;v<=hi;v++) if(hist[v]){ cum+=hist[v]; if(v-cum<mn) mn=v-cum; hist[v]=0; }
  return mn-EXTRA-XG;
}
static int strip_box(ll k1,ll k2,ll D1,ll D2){
  ll e1=D1+nT-q; ll alo=k2-q-1; if(alo<0)alo=0; ll ahi=k1-1<e1?k1-1:e1; if(alo>ahi) return 0;
  if(q+1-k2+alo<1 && 0) return 0;
  ll cand[3]={alo,ahi,(alo+ahi)/2};
  for(int x=0;x<3;x++){ ll a=cand[x], b=e1-a;
    ll jmin=k1-a, tmin=q+1-k2+a; if(jmin<3||tmin<1) continue;       // defect type (1,3) reachable at every point
    ll s=chainG(k1,k2,D1,D2,a,b); if(s<0) continue;
    int ok=1; for(ll k=k1;k<=k2&&ok;k++){ if(flag(k,0)) continue; ll r1=k-1-D2, r2=k-1-D1; if(r1<0)r1=0; if(r2>nT)r2=nT; if(r1>r2) continue; if(!defect_rec(k,r1,r2,1,3)) ok=0; }
    if(ok&&getenv("CHECKSTRIP")){ for(ll k=k1;k<=k2;k++) for(ll D=D1;D<=D2;D++){ nchk++; if(chainG(k,k,D,D,a,b)<0) nchkviol++; } }
    if(ok){ if(s<minsl)minsl=s; return 1; } }
  return 0;
}
static void strip_solve(ll k1,ll k2,ll D1,ll D2){
  // region: k in [k1,k2], D in [D1,D2], D<=k-1, k-1-D<=nT
  if(D2>k2-1) D2=k2-1; if(k1<D1+1) k1=D1+1; if(k2>nT+1+D2) k2=nT+1+D2; if(D1<k1-1-nT) D1=k1-1-nT;
  if(k1>k2||D1>D2) return;
  nstrip++;
  int full=(D2<=k1-1)&&(k2-1-D1<=nT);
  if(full && strip_box(k1,k2,D1,D2)) return;
  if(k1==k2&&D1==D2){ nstripfall++; solve(k1,k1,k1-1-D1,k1-1-D1); return; }
  if(k2-k1>=4*(D2-D1)||D1==D2){ ll km=(k1+k2)/2; strip_solve(k1,km,D1,D2); strip_solve(km+1,k2,D1,D2); }
  else { ll Dm=(D1+D2)/2; strip_solve(k1,k2,D1,Dm); strip_solve(k1,k2,Dm+1,D2); }
}
static void strip_all(ll kmin){ strip_solve(kmin,N,0,DS); }
// m=1: TU, or UU(no pads, jj=2) with single bridge LB>=4 (j=2,t=0)
static ll nfail1=0;
static int m1_rec(ll k,ll r1,ll r2){
  if(defect_box(k,r1,r2,1,1)) return 1;
  if(defect_box(k,r1,r2,0,2) && lemmaG(k,k,r1,r2,2,0)>=0) return 1;
  if(r1==r2) return 0; ll rm=(r1+r2)/2; return m1_rec(k,r1,rm)&&m1_rec(k,rm+1,r2);
}
static ll U2f(ll n){ double lo=n/3.0, hi=n/2.0; ll good=0,tw=0;
  for(int p=(int)lo; p<=(int)hi+1; p++){ if(p<=lo||p>hi||p<2||spf[p]!=p) continue; if(p%15!=7&&p%15!=8) good++;
    int p2=p+2; if(p2<=hi&&p2>lo&&p2<=NMAX&&spf[p2]==p2) tw++; } return good-tw; }

// ---- tests ----
static unsigned long long rs=88172645463325252ULL; static ll rnd(ll m){ rs^=rs<<13; rs^=rs>>7; rs^=rs<<17; return (ll)(rs%(unsigned long long)m); }
static void test_lb(ll trials){ ll bad=0;
  for(ll s=0;s<trials;s++){ ll i=rnd(N),j=rnd(N); ll a=i+rnd(N-i), b=j+rnd(N-j); if(a==b) continue;
    if(lbev(i,j)>gam(0,U[a],U[b])) bad++; if(lbtt(i,j)>gam(2,U[a],U[b])) bad++;
    if(nT>1){ ll i2=rnd(nT),j2=rnd(nT); ll a2=i2+rnd(nT-i2), b2=j2+rnd(nT-j2); if(a2!=b2 && lbE(i2,j2)>gam(1,T[a2],T[b2])) bad++; } }
  // tier-1 directly on random pairs (envelope off)
  int sv=envon; envon=0; for(ll s=0;s<trials;s++){ ll a=rnd(N),b=rnd(N); if(a==b) continue; if(lbev(a,b)>gam(0,U[a],U[b])||lbtt(a,b)>gam(2,U[a],U[b])) bad++;
    if(nT>1){ ll a2=rnd(nT),b2=rnd(nT); if(a2!=b2&&lbE(a2,b2)>gam(1,T[a2],T[b2])) bad++; } } envon=sv;
  printf("LBTEST n=%lld bad=%lld\n",n,bad); }
static int point_ok(ll k,ll r,ll m){ ll jlo=m+1-(nT-r); if(jlo<1)jlo=1; ll jhi=k<m+1?k:m+1;
  for(ll j=jhi;j>=jlo;j--){ ll t=m+1-j; if(lemmaG(k,k,r,r,j,t)<0) continue; int tp=t>=1, jj=j<3?(int)j:3; if(defect_box(k,r,r,tp,jj)) return 1; } return 0; }
static void test_point(ll kmin){ ll pf=0,viol=0,cnt=0; for(ll k=kmin;k<=N;k++){ ll top=k-1<nT?k-1:nT; for(ll r=0;r<=top;r++){ int okq=point_ok(k,r,q);
      for(ll m=1;m<=q;m++){ int ok=(m==q)?okq:point_ok(k,r,m); cnt++; if(!ok){ pf++; if(okq) viol++; } } } }
  printf("POINT n=%lld configs=%lld pointfails=%lld mq_ok_but_m_fails=%lld\n",n,cnt,pf,viol); }
int main(int argc,char**argv){
  if(argc<6){fprintf(stderr,"usage: lo hi stride offset out [EXN] [NMAX]\n");return 1;}
  ll lo=atoll(argv[1]),hi=atoll(argv[2]); int stride=atoi(argv[3]),off=atoi(argv[4]); FILE*f=fopen(argv[5],"a");
  if(argc>6) EXN=atoi(argv[6]); if(argc>7) NMAX=atoi(argv[7]); else NMAX=hi+10;
  init(); if(getenv("XG")) XG=atoll(getenv("XG")); if(getenv("SCAP")) SCAP=atoll(getenv("SCAP")); if(getenv("DS")) DS=atoll(getenv("DS"));
  for(n=lo+off;n<=hi;n+=stride){
    mk(); g_n=n;
    ll u2=U2f(n); ll kB=u2>=0?u2/4:-((-u2+3)/4); ll kmin=kB+1; if(kmin<2)kmin=2;
    if(4*(N+1)>flgcap){ flgcap=4*(N+1); flg=realloc(flg,flgcap); } memset(flg,-1,4*(N+1));
    nbox=0;nfail=0;nfail1=0;minsl=1LL<<60;failstr[0]=0;nG=0;
    nstrip=nstripfall=0;
    if(DS>0){ if(kmin<=N) solve(kmin,N,0,(N-1<nT?N-1:nT)); INSTRIP=1; strip_all(kmin); INSTRIP=0; }
    else if(kmin<=N) solve(kmin,N,0,(N-1<nT?N-1:nT));
    for(ll k=kmin;k<=N;k++){ ll top=k-1<nT?k-1:nT; if(!m1_rec(k,0,top)){ nfail1++; if(strlen(failstr)<400) sprintf(failstr+strlen(failstr),"m1:%lld",k);} }
    if(getenv("TESTLB")) test_lb(atoll(getenv("TESTLB")));
    if(getenv("TESTPT")) test_point(kmin);
    fprintf(f,"%lld %lld %lld %lld %lld %lld %lld %lld %lld %s",n,q,N,kmin,nbox,nG,nfail,nfail1,minsl,failstr[0]?failstr:"-"); if(DS>0) fprintf(f," DS %lld strip %lld fall %lld",DS,nstrip,nstripfall); if(getenv("CHECKSTRIP")) fprintf(f," chk %lld viol %lld",nchk,nchkviol); fprintf(f,"\n"); fflush(f);
  }
  return 0; }
