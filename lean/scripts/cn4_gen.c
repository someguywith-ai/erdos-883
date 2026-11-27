// L12: certificate generator for Erdos883/CnCheck4.lean (mode P, m-range boxes + family C).
// Mirrors leaf4 / chkT4 exactly (ℕ arithmetic, truncated subtraction, floors, grouped models).
// usage: cn4_gen nL nH [outdir modname]          emit certificate (one interval [nL,nH])
//        cn4_gen -stat nL nH                       statistics only
// env: NOMR=1 (no m-ranges), NOC=1 (no family C), GS="8,32" (group sizes tried), LIM (theorem chunk cost)
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>
typedef long long ll;
typedef unsigned long long ull;
typedef __int128 i128;
#define KB 32
#define MAXN 200000
static int N, NT;
static int *U, *T;
static ull *qx, *QU, *QT;
static int W, W2;
static ll sub(ll a, ll b){ return a > b ? a - b : 0; }
static ll mn(ll a,ll b){ return a<b?a:b; }
static ll mx(ll a,ll b){ return a>b?a:b; }
static int isprime(ll p){ if(p<2) return 0; for(ll e=2;e*e<=p;e++) if(p%e==0) return 0; return 1; }
static void rhoAB(ll x, ll *A, ll *B){
  ll y=x; while(y%2==0) y/=2; while(y%3==0) y/=3;
  ll a=1,b=1;
  for(ll d=5; ; d+=2){
    if(y<=1) break;
    if(y<d*d){ if(isprime(y)&&y>=5){ a*=(y-1); b*=y; } else { a=0; b=1; } break; }
    if(y%d==0){ if(isprime(d)){ a*=(d-1); b*=d; while(y%d==0) y/=d; } else { a=0;b=1; break; } }
  }
  *A=a; *B=b;
}
static int cmpx(const void*p,const void*q){ int x=*(int*)p,y=*(int*)q; if(qx[x]<qx[y]) return -1; if(qx[x]>qx[y]) return 1; return x<y?-1:x>y; }
static const int Lp[12]={5,7,11,13,17,19,23,29,31,37,41,43};
static int split(ll n,int m){ for(int I=0;I<(1<<m);I++){ i128 a=1,b=1; for(int i=0;i<m;i++){ if(I>>i&1) a*=Lp[i]; else b*=Lp[i]; } if(a<=n&&b<=n) return 1; } return 0; }
static i128 P2K;
static ll lbEv(ll nL,ull a,ull b){ i128 P=(i128)nL*a*b, E=((i128)1<<W2)*P2K; if(P<=E) return 0; return (ll)((P-E)/(2*P2K)); }
static ll lbT (ll nL,ull a,ull b){ i128 P=(i128)nL*a*b, E=3*((i128)1<<W2)*P2K; if(P<=E) return 0; return (ll)((P-E)/(6*P2K)); }
static ll lbE (ll nL,ull a,ull b){ i128 P=(i128)nL*a*b, E=2*((i128)1<<W2)*P2K; if(P<=E) return 0; return (ll)((P-E)/(3*P2K)); }
static ll lt1(ll nL,ull a){ i128 P=(i128)nL*a, E=3*((i128)1<<W)*((i128)1<<KB); if(P<=E) return 0; return (ll)((P-E)/(6*((i128)1<<KB))); }
static ll lu1(ll nL,ull a){ i128 P=(i128)nL*a, E=2*((i128)1<<W)*((i128)1<<KB); if(P<=E) return 0; return (ll)((P-E)/(3*((i128)1<<KB))); }
static int NQ=-1, NTQ=-1; static char *BASE=NULL;
static ull qU(ll a){ int b= NQ>=0?NQ:N; return (a>=0&&a<b)?QU[a]:0; }
static ull qT(ll a){ int b= NTQ>=0?NTQ:NT; return (a>=0&&a<b)?QT[a]:0; }
static ull qd(int isT, ll a){ return isT? qT(a) : qU(a); }
static ll xsM(ll k0,ll j,ll q){ return q<sub(j,2)? sub(k0,j)+q : sub(k0,1); }
// entryP
static ll entryP(ll nE, ll D1, ll pen, int isE, int T0, ll a0, int T1, ll a1){
  ull q0=qd(T0,a0), q1=qd(T1,a1);
  if(isE) return sub(lbE(nE,q0,q1),D1);
  if(!T0 && !T1) return sub(lbEv(nE,q0,q1),D1)+sub(lbT(nE,q0,q1),pen);
  return 0;
}
// ---- groups (CnPGroup.groupsOf with parameter G)
static ll gd1[1<<16], gd2[1<<16], gv[1<<16]; static int ng;
static void groupsOf(ll G, ll m, ll t){
  ll cand[4]={1, sub(t,1), t, t+1}; ll cuts[8]; int nc=0; cuts[nc++]=0; ll prev=0;
  for(int i=0;i<4;i++){ ll x=cand[i]; if(x<m && prev<x){ cuts[nc++]=x; prev=x; } }
  cuts[nc++]=m; ng=0;
  for(int i=0;i+1<nc;i++){ ll a=cuts[i], b=cuts[i+1]; if(a<b){ ll s=(b-a+G-1)/G; for(ll k=0;k<G;k++){ ll p=a+k*s; if(!(p<b)) continue; ll e= a+(k+1)*s < b ? a+(k+1)*s : b; gd1[ng]=p; gd2[ng]=e-1; ng++; } } }
}
static int dT; static ll dA;
static int regTU(ll t,ll j,ll i1,ll i2){ return i1<=i2 && ((i1==0&&i2==0&&1<=t) || (1<=i1&&i2<t) || (t<=i1&&i2<t+j)); }
static void envTU(ll NTv,ll r1,ll k0,ll j,ll t,ll X,ll i1,ll i2){
  if(i1<t){ dT=1; dA= (i1==0)? X : sub(NTv,r1)-0; if(i1!=0){ dA= sub(sub(NTv,r1),t)+mn(sub(i1,1)/2, sub(sub(sub(t,1),1),sub(i2,1)/2)); } }
  else { dT=0; dA= sub(k0,j)+mn(sub(sub(j,1),sub(i2,t))/2, sub(sub(j,1), sub(sub(j,1),sub(i1,t))/2)); } }
static int regUU(ll t,ll j,ll k0,ll i1,ll i2){ return i1<=i2 && j<=k0 && 2<=j && ((i1==0&&i2==0) || (1<=i1&&i2<=t) || (t<i1&&i2<=sub(t+j,1))); }
static void envUU(ll NTv,ll r1,ll k0,ll j,ll t,ll Y,ll i1,ll i2){
  if(i1==0){ dT=0; dA=Y; }
  else if(i1<=t){ dT=1; dA=sub(sub(NTv,r1),t)+mn(sub(i1,1)/2, sub(sub(t,1),sub(i2,1)/2)); }
  else { dT=0; dA=xsM(k0,j, mn(sub(sub(j,2),sub(sub(i2,1),t))/2, sub(sub(sub(j,1),1), sub(sub(j,2),sub(sub(i1,1),t))/2))); } }
static void gvalTU_all(ll nE,ll D1,ll pen,ll NTv,ll r1,ll k0,ll j,ll t,ll X){
  for(int g=0; g<ng; g++){ ll a=gd1[g], b=gd2[g]; ll v=0;
    if(regTU(t,j,a,b) && regTU(t,j,a+1,b+1) && (b<t || t<=a)){
      envTU(NTv,r1,k0,j,t,X,a,b); int T0=dT; ll a0=dA; envTU(NTv,r1,k0,j,t,X,a+1,b+1); int T1=dT; ll a1=dA;
      v=entryP(nE,D1,pen,a<t,T0,a0,T1,a1); }
    gv[g]=v; } }
static ll uuE(ll t){ return t==0?0:t+1; }
static void gvalUU_all(ll nE,ll D1,ll pen,ll NTv,ll r1,ll k0,ll j,ll t,ll Y){
  ll tE=uuE(t);
  for(int g=0; g<ng; g++){ ll a=gd1[g], b=gd2[g]; ll v=0;
    if(regUU(t,j,k0,a,b) && regUU(t,j,k0,a+1,b+1) && (b<tE || tE<=a)){
      envUU(NTv,r1,k0,j,t,Y,a,b); int T0=dT; ll a0=dA; envUU(NTv,r1,k0,j,t,Y,a+1,b+1); int T1=dT; ll a1=dA;
      v=entryP(nE,D1,pen,a<tE,T0,a0,T1,a1); }
    gv[g]=v; } }
static int contig(ll M){ ll a=0; for(int g=0; g<ng; g++){ if(!(gd1[g]==a && gd1[g]<=gd2[g])) return 0; a=gd2[g]+1; } return M<=a; }
static int goodWm(ll M){ // goodW on groups with value < M
  static int idx[1<<16]; int k=0; for(int g=0;g<ng;g++) if(gv[g]<M) idx[k++]=g;
  for(int x=0;x<k;x++){ ll v=gv[idx[x]], c=0; for(int y=0;y<k;y++){ int h=idx[y]; if(gv[h]<=v) c+=gd2[h]+1-gd1[h]; } if(c>v) return 0; }
  return 1; }
// ---- leaf4 (exact mirror)
static int NTH; static ll nLg;
static ll lastcost;
static int leaf4(ll m0,ll m1,ll D0,ll D1,ll r0,ll r1,int kind,int sh,ll p,ll G){
  ll nE=mx(mx(nLg,6*m0),sub(6*r0,3)); ll NTL=(nE+3)/6; ll k0=D0+r0+1; ll D1p=mn(D1,sub(sub(N,1),r0)); ll r1p=mn(r1,NTH);
  ll Lt=lt1(nE,qU(k0-1)); ll NCU=sub(N,lu1(nE,qU(k0-1)));
  if(kind==0){ ll t1=sub(m1+1,p);
    if(sh==0){ if(!(1<=m0&&m0<=m1&&1<=p&&(p+1<=m0||(m0==m1&&p<=m0))&&p<=k0&&t1+r1p<=NTL&&1+r1p<=Lt)) return 0;
      groupsOf(G,m1,t1); gvalTU_all(nE,D1p,r1p+t1,NTL,r1p,k0,p,t1,sub(sub(Lt,1),r1p)); }
    else { if(!(1<=m0&&m0<=m1&&2<=p&&(p<=m0||(m0==m1&&p<=m0+1))&&p<=k0&&t1+r1p<=NTL&&2+NCU<=k0)) return 0;
      groupsOf(G,m1,t1); gvalUU_all(nE,D1p,r1p+t1,NTL,r1p,k0,p,t1,sub(sub(k0,2),NCU)); }
    lastcost=ng; return contig(m1)&&goodWm(m1);
  } else if(kind==1){ ll j1=sub(m1+1,p);
    if(sh==0){ if(!(1<=m0&&m0<=m1&&1<=p&&p<=m0&&j1<=k0&&p+r1p<=NTL&&1+r1p<=Lt)) return 0;
      groupsOf(G,m1,p); gvalTU_all(nE,D1p,r1p+p,NTL,r1p,k0,j1,p,sub(sub(Lt,1),r1p)); }
    else { if(!(1<=m0&&m0<=m1&&p+1<=m0&&j1<=k0&&p+r1p<=NTL&&2+NCU<=k0)) return 0;
      groupsOf(G,m1,p); gvalUU_all(nE,D1p,r1p+p,NTL,r1p,k0,j1,p,sub(sub(k0,2),NCU)); }
    lastcost=ng; return contig(m1)&&goodWm(m1);
  } else if(kind==2){ ll m=m0, w=sub(r1,r0), t0=sub(m0+1,p), t1=sub(t0,w), Mp=sub(m0,w); ll aT=sub(sub(NTL,r0),t0); ll b=sub(k0,p); ll pen=r0+t0;
    ll lam;
    if(sh==0){ if(!(1<=m0&&m0==m1&&1<=p&&p+w+1<=m0&&p<=k0&&t0+r0<=NTL&&1+r0+w<=Lt)) return 0;
      groupsOf(G,Mp,t1); gvalTU_all(nE,D1p,pen,NTL,r0+w,k0,p,t1,sub(sub(Lt,1),r0+w));
      ll PT=aT+sub(sub(t1,1),1)/2, QT_=aT+(sub(t1,1)+1)/2, PU=b+sub(p,1)/2, QU_=b+(p+1)/2;
      lam=mn(mn(entryP(nE,D1p,pen,1,1,PT,1,QT_),entryP(nE,D1p,pen,1,1,QT_,1,PT)),mn(entryP(nE,D1p,pen,0,0,PU,0,QU_),entryP(nE,D1p,pen,0,0,QU_,0,PU)));
    } else { if(!(1<=m0&&m0==m1&&2<=p&&p+w<=m0&&p<=k0&&t0+r0<=NTL&&2+NCU<=k0)) return 0;
      ll kB=(p==2&&w>0)? sub(k0,1) : k0;
      groupsOf(G,Mp,t1); gvalUU_all(nE,D1p,pen,NTL,r0+w,kB,p,t1,sub(sub(k0,2),NCU));
      ll PT=aT+sub(t1,1)/2, QT_=aT+(t1+1)/2, PU=b+sub(p,2)/2, QU_=b+p/2;
      lam=mn(mn(entryP(nE,D1p,pen,1,1,PT,1,QT_),entryP(nE,D1p,pen,1,1,QT_,1,PT)),mn(entryP(nE,D1p,pen,0,0,PU,0,QU_),entryP(nE,D1p,pen,0,0,QU_,0,PU)));
    }
    if(w>0){ gd1[ng]=Mp; gd2[ng]=m-1; gv[ng]=lam; ng++; }
    lastcost=ng; return contig(m)&&goodWm(m);
  }
  return 0;
}
// ---- cover
static int NOMR=0, NOC=0, NGS=2; static ll GS[8]={8,32};
static long nleaves, nfails, nevals, nleafC, nleafMR; static long costsum;
static int lk, lsh; static ll lp, lG;
static int pickc(ll lo,ll hi,ll *c){ int nc=0; if(lo>hi) return 0; ll span=hi-lo;
  if(span<=16){ for(ll x=lo;x<=hi;x++) c[nc++]=x; }
  else { for(int i=0;i<=16;i++) c[nc++]=lo+span*i/16; c[nc++]=lo+1; c[nc++]=lo+2; c[nc++]=hi-1; c[nc++]=hi-2; }
  return nc; }
static int tryleaf(ll m0,ll m1,ll D0,ll D1,ll r0,ll r1,int kind,int sh,ll p){
  for(int gi=0; gi<NGS; gi++){ ll G=GS[gi]; nevals++; if(leaf4(m0,m1,D0,D1,r0,r1,kind,sh,p,G)){ lk=kind; lsh=sh; lp=p; lG=G; return 1; }
    if(G>=m1) break; }
  return 0; }
static int boxok(ll m0,ll m1,ll D0,ll D1,ll r0,ll r1,int exh){
  ll k0=D0+r0+1; ll c[64]; int nc; ll r1p=mn(r1,NTH);
  int single=(m0==m1);
  // family A: j=p
  for(int sh=0; sh<2; sh++){
    ll jl = sh==0?1:2; ll jh = sh==0 ? (single? m0 : m0-1) : (single? m0+1 : m0); if(jh>k0) jh=k0;
    ll jmin = mx(jl, (ll)m1+1-(ll)(NTH-r1p)); // t1 + r1' <= NT
    if(exh){ for(ll j=jh;j>=jmin;j--) if(tryleaf(m0,m1,D0,D1,r0,r1,0,sh,j)) return 1; }
    else { nc=pickc(jmin,jh,c); for(int i=0;i<nc;i++) if(tryleaf(m0,m1,D0,D1,r0,r1,0,sh,c[i])) return 1; }
    if(!single){ // family B: t=p
      ll tl = sh==0?1:0; ll th = sh==0? m0 : m0-1; ll tmin=mx(tl,(ll)m1+1-k0); ll tmax=mn(th,NTH-r1p);
      if(exh){ for(ll t=tmin;t<=tmax;t++) if(tryleaf(m0,m1,D0,D1,r0,r1,1,sh,t)) return 1; }
      else { nc=pickc(tmin,tmax,c); for(int i=0;i<nc;i++) if(tryleaf(m0,m1,D0,D1,r0,r1,1,sh,c[i])) return 1; }
    } else if(sh==1){ // UU0 (t=0) at single m is family A with j=m+1 (covered); also family B t=0
    }
  }
  if(single && r1>r0 && !NOC){ ll w=r1-r0;
    for(int sh=0; sh<2; sh++){ ll jl= sh==0?1:2; ll jh = sh==0? m0-w-1 : m0-w; if(jh>k0) jh=k0;
      ll jmin=mx(jl, m0+1-(NTH-r0));
      if(exh){ for(ll j=jh;j>=jmin;j--) if(tryleaf(m0,m1,D0,D1,r0,r1,2,sh,j)) return 1; }
      else { nc=pickc(jmin,jh,c); for(int i=0;i<nc;i++) if(tryleaf(m0,m1,D0,D1,r0,r1,2,sh,c[i])) return 1; }
    } }
  return 0;
}
typedef struct { int ty, kind, sh; int l, r; ll p, G, mid, cost; ll m0,m1,D0,D1,r0,r1; } Node;
static Node *nodes; static int nn, nnmax;
static int Mq;
static int cover(ll m0,ll m1,ll D0,ll D1,ll r0,ll r1){
  if(nn>=nnmax){ fprintf(stderr,"too many nodes\n"); exit(1); }
  int id=nn++; Node *x=&nodes[id]; x->m0=m0; x->m1=m1; x->D0=D0; x->D1=D1; x->r0=r0; x->r1=r1;
  if(N<D0+r0+1 || NTH<r0){ x->ty=0; x->cost=1; return id; }
  ll D1e=mn(D1,sub(sub(N,1),r0)), r1e=mn(r1,NTH);
  int pt=(D0>=D1e && r0>=r1e && m0==m1);
  if(boxok(m0,m1,D0,D1,r0,r1,pt)){ nleaves++; if(lk==2) nleafC++; if(m0<m1) nleafMR++; x->ty=1; x->kind=lk; x->sh=lsh; x->p=lp; x->G=lG; x->cost=lastcost+5; costsum+=lastcost; return id; }
  if(pt){ nfails++; if(nfails<5) printf("  FAIL nL=%lld m=%lld D=%lld r=%lld\n",nLg,m0,D0,r0); x->ty=0; x->cost=1; return id; }
  double fD=(double)(D1e-D0)/N, fr=(double)(r1e-r0)/(NTH+1), fm=(double)(m1-m0)/(Mq>0?Mq:1);
  int L,R; ll c; int ty;
  ll NTL=(mx(nLg,6*m0)+3)/6;
  if(m1>m0 && (NOMR || (m1-m0<=32 && (ll)(NTL-r1e)+D0+r0+1-(m1+1)<0) || (fm>=fD && fm>=fr))){ c=(m0+m1)/2; ty=4; L=cover(m0,c,D0,D1,r0,r1); R=cover(c+1,m1,D0,D1,r0,r1); }
  else if(D1e>D0 && fD>=fr){ c=(D0+D1e)/2; ty=2; L=cover(m0,m1,D0,c,r0,r1); R=cover(m0,m1,c+1,D1,r0,r1); }
  else if(r1e>r0){ c=(r0+r1e)/2; ty=3; L=cover(m0,m1,D0,D1,r0,c); R=cover(m0,m1,D0,D1,c+1,r1); }
  else { c=(D0+D1e)/2; ty=2; L=cover(m0,m1,D0,c,r0,r1); R=cover(m0,m1,c+1,D1,r0,r1); }
  x=&nodes[id]; x->ty=ty; x->mid=c; x->l=L; x->r=R; x->cost=nodes[L].cost+nodes[R].cost+1; return id;
}
static void ser(FILE*F,int id,int *first){
  Node *x=&nodes[id]; const char*sep= *first? "" : ","; *first=0;
  if(x->ty==0) fprintf(F,"%s0",sep);
  else if(x->ty==1) fprintf(F,"%s1,%d,%d,%lld,%lld",sep,x->kind,x->sh,x->p,x->G);
  else { fprintf(F,"%s%d,%lld",sep,x->ty,x->mid); ser(F,x->l,first); ser(F,x->r,first); }
}
static char chkpre[256]; static const char *okname="boxOK4_of_chk";
static ll LIM=3000; static int nchunk; static char *termbuf; static size_t termlen; static FILE *TF;
static void tappend(const char*s){ size_t k=strlen(s); memcpy(termbuf+termlen,s,k); termlen+=k; termbuf[termlen]=0; }
static void emitbox(int id,ll nL,ll nH){
  Node *x=&nodes[id]; char b[256];
  if(x->cost<=LIM || x->ty<2){
    int k=nchunk++; int first=1;
    fprintf(TF,"def t%d : List ℕ := [",k); ser(TF,id,&first); fprintf(TF,"]\n");
    fprintf(TF,"theorem b%d : %s %lld %lld %lld %lld %lld %lld t%d = true := by decide +kernel\n",k,chkpre,x->m0,x->m1,x->D0,x->D1,x->r0,x->r1,k);
    sprintf(b,"(%s hb b%d)",okname,k); tappend(b); return; }
  sprintf(b,"(boxOK4_split%c %lld ",x->ty==2?'D':(x->ty==3?'R':'M'),x->mid); tappend(b);
  emitbox(x->l,nL,nH); tappend(" "); emitbox(x->r,nL,nH); tappend(")");
}
static void setup(int nH){
  N=NT=0; for(int x=1;x<=nH;x++){ if(x%6==1||x%6==5) U[N++]=x; else if(x%6==3) T[NT++]=x; }
  qsort(U,N,sizeof(int),cmpx); qsort(T,NT,sizeof(int),cmpx);
  for(int a=N-1;a>=0;a--){ ull v=qx[U[a]]; QU[a]= (a==N-1||v<QU[a+1])? v : QU[a+1]; }
  for(int a=NT-1;a>=0;a--){ ull v=qx[T[a]]; QT[a]= (a==NT-1||v<QT[a+1])? v : QT[a+1]; }
  W=0; { i128 p=1; while(W<11 && p*Lp[W]<=nH){ p*=Lp[W]; W++; } }
  W2=0; while(W2<11 && split(nH,W2+1)) W2++;
  NTH=(nH+3)/6;
}
static void packed(FILE*F,const char*name,ull *v,int len){
  fprintf(F,"def %s : ℕ := 0x",name); if(len==0){ fprintf(F,"0\n"); return; }
  for(int i=len-1;i>=0;i--) fprintf(F,"%010llx",v[i]); fprintf(F,"\n");
}
int main(int argc,char**argv){
  P2K=((i128)1)<<64; nnmax=8000000; nodes=malloc(sizeof(Node)*nnmax); termbuf=malloc(1<<26);
  if(getenv("LIM")) LIM=atoll(getenv("LIM")); NOMR=getenv("NOMR")!=NULL; NOC=getenv("NOC")!=NULL;
  if(getenv("GS")){ NGS=0; char *s=strdup(getenv("GS")); for(char *t=strtok(s,","); t; t=strtok(NULL,",")) GS[NGS++]=atoll(t); }
  U=malloc(sizeof(int)*MAXN); T=malloc(sizeof(int)*MAXN); QU=malloc(sizeof(ull)*MAXN); QT=malloc(sizeof(ull)*MAXN); qx=malloc(sizeof(ull)*(MAXN+1));
  int stat = !strcmp(argv[1],"-stat");
  int nL=atoi(argv[1+stat]), nH=atoi(argv[2+stat]);
  for(int x=1;x<=nH;x++){ ll A,B; rhoAB(x,&A,&B); qx[x]=(ull)(((i128)A<<KB)/B); }
  setup(nH); nLg=nL; Mq=nH/6;
  if(getenv("QFILE")){ // shared base (agent L13): tables of the base, W/W2 of the base
    FILE *qf=fopen(getenv("QFILE"),"r"); char nm[8]; int c;
    fscanf(qf,"%7s %d",nm,&c); NQ=c; for(int i=0;i<c;i++) fscanf(qf,"%llu",&QU[i]);
    fscanf(qf,"%7s %d",nm,&c); NTQ=c; for(int i=0;i<c;i++) fscanf(qf,"%llu",&QT[i]);
    fclose(qf); W=atoi(getenv("BW")); W2=atoi(getenv("BW2")); BASE=getenv("BASE"); }
  clock_t c0=clock();
  nn=0; int root=cover(1,Mq,0,N,0,NTH);
  double tg=(double)(clock()-c0)/CLOCKS_PER_SEC;
  printf("[%d,%d] N=%d NT=%d W=%d W2=%d q=%d %s fails=%ld leaves=%ld (famC=%ld mrange=%ld) nodes=%d evals=%ld groups=%ld gen=%.1fs\n",nL,nH,N,NT,W,W2,Mq,nfails?"FAIL":"PASS",nfails,nleaves,nleafC,nleafMR,nn,nevals,costsum,tg);
  if(!stat && argc>4){
    char fn[512]; sprintf(fn,"%s/%s.lean",argv[3],argv[4]); TF=fopen(fn,"w");
    if(BASE){
      fprintf(TF,"import Erdos883.CnCheck4\nimport Erdos883.CnP2Certs.%s\n\n/-! Mode-P certificate (m-ranges + family C, agent L12) for all n in [%d, %d] on agent L13's shared base `%s` (generated by scripts/cn4_gen.c). -/\n\nset_option maxRecDepth 100000\n\nnamespace Erdos883.CnP4.%s\n\nopen Erdos883.Cn Erdos883.CnP Erdos883.CnP2\n\n",BASE,nL,nH,BASE,argv[4]);
      fprintf(TF,"theorem hb : BaseOK4 %d %d %d %d %s.QU %s.QT := baseOK_restrict (nH := %d) %s.ok (by norm_num)\n\n",nH,N,W,W2,BASE,BASE,nH,BASE);
      sprintf(chkpre,"chkBox4N %d %d %d %d %d %s.QU %s.QT",nL,nH,N,W,W2,BASE,BASE); okname="boxOK4_of_chkN";
    } else {
    fprintf(TF,"import Erdos883.CnCheck4\n\n/-! Mode-P certificate (m-ranges + family C) for all n in [%d, %d] (generated by scripts/cn4_gen.c). -/\n\nset_option maxRecDepth 100000\n\nnamespace Erdos883.CnP4.%s\n\nopen Erdos883.Cn Erdos883.CnP\n\n",nL,nH,argv[4]);
    fprintf(TF,"def uL : List ℕ := ["); for(int i=0;i<N;i++) fprintf(TF,"%s%d",i?",":"",U[i]); fprintf(TF,"]\n");
    fprintf(TF,"def tL : List ℕ := ["); for(int i=0;i<NT;i++) fprintf(TF,"%s%d",i?",":"",T[i]); fprintf(TF,"]\n");
    packed(TF,"QU",QU,N); packed(TF,"QT",QT,NT);
    fprintf(TF,"\ndef C : CertP := ⟨uL, tL, QU, QT, %d, %d, []⟩\n\n",W,W2);
    fprintf(TF,"theorem hb : baseP %d C = true := by decide +kernel\n\n",nH);
    sprintf(chkpre,"chkBox4 %d %d C",nL,nH); okname="boxOK4_of_chk";
    }
    nchunk=0; termlen=0; termbuf[0]=0; emitbox(root,nL,nH);
    fprintf(TF,"\ntheorem statement : ∀ n, %d ≤ n → n ≤ %d → ∀ A : Finset ℕ, A ⊆ Finset.Icc 1 n → f n < A.card →\n    ∀ m, 1 ≤ m → m ≤ n / 6 → HasCycle A (2 * m + 1) :=\n  %s hb\n    %s\n\nend Erdos883.CnP4.%s\n",nL,nH,BASE?"statement_of_boxOK4N":"statement_of_boxOK4",termbuf,argv[4]);
    fclose(TF);
    printf("chunks=%d\n",nchunk);
  }
  return nfails?1:0;
}
