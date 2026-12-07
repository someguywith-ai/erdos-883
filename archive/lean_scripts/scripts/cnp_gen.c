// L10: mode-P conservative criterion (product-form sieve bounds), certificate generator.
// Mirrors Erdos883/CnPCheck.lean exactly (ℕ arithmetic, truncated subtraction, floors).
// usage: cnp_gen nL nH [outdir [modname]]      (one certificate valid for all n in [nL,nH])
//        cnp_gen -scan nlo nhi DELTA            (statistics only, intervals of length DELTA)
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
typedef long long ll;
typedef unsigned long long ull;
typedef __int128 i128;
#define KB 32
#define MAXN 200000
static int N, NT;              // at nH
static int *U, *T;             // rank lists at nH
static ull *qx;                // q(x) = floor(2^32 * rho5(x))
static ull *QU, *QT;           // suffix-min tables (nondecreasing)
static int W, W2; static ll nLg; static int nHg;
static ll sub(ll a, ll b){ return a > b ? a - b : 0; }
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
// bounds (must equal the Lean definitions)
static i128 P2K; // 2^64
static ll lbEv(ll nL,ull a,ull b){ i128 P=(i128)nL*a*b, E=((i128)1<<W2)*P2K; if(P<=E) return 0; return (ll)((P-E)/(2*P2K)); }
static ll lbT (ll nL,ull a,ull b){ i128 P=(i128)nL*a*b, E=3*((i128)1<<W2)*P2K; if(P<=E) return 0; return (ll)((P-E)/(6*P2K)); }
static ll lbE (ll nL,ull a,ull b){ i128 P=(i128)nL*a*b, E=2*((i128)1<<W2)*P2K; if(P<=E) return 0; return (ll)((P-E)/(3*P2K)); }
static ll lt1(ll nL,ull a){ i128 P=(i128)nL*a, E=3*((i128)1<<W)*((i128)1<<KB); if(P<=E) return 0; return (ll)((P-E)/(6*((i128)1<<KB))); }
static ll lu1(ll nL,ull a){ i128 P=(i128)nL*a, E=2*((i128)1<<W)*((i128)1<<KB); if(P<=E) return 0; return (ll)((P-E)/(3*((i128)1<<KB))); }
static ull qU(ll a){ return (a>=0&&a<N)?QU[a]:0; }
static ull qT(ll a){ return (a>=0&&a<NT)?QT[a]:0; }
static ll ilIdx(ll L,ll k){ return (k%2==0)? sub(sub(L,1),k/2) : k/2; }
// descriptors
static int dT; static ll dA;
static void bmTU(ll NTv,ll r1,ll k0,ll j,ll t,ll X,ll i){ if(i<t){ dT=1; dA= (i==0)? X : sub(NTv,r1+t)+ilIdx(sub(t,1),i-1); } else { dT=0; dA=sub(k0,j)+ilIdx(j,sub(sub(j,1),i-t)); } }
static ll xsM(ll k0,ll j,ll q){ return q<sub(j,2)? sub(k0,j)+q : sub(k0,1); }
static void bmUU(ll NTv,ll r1,ll k0,ll j,ll t,ll Y,ll i){ if(i==0){dT=0;dA=Y;} else if(i<=t){ dT=1; dA=sub(NTv,r1+t)+ilIdx(t,i-1);} else { dT=0; dA=xsM(k0,j,ilIdx(sub(j,1),sub(j,2+(i-1-t)))); } }

// ---- grouped evaluation (mirrors Erdos883/CnPGroup.lean: groupsOf, envTU/envUU, regTU/regUU, gval, goodW)
static int GRP=0; static const int GSZ=8;
static ll gd1[4096], gd2[4096], gv[4096]; static int ng;
static void groupsOf(ll m, ll t){
  ll cand[4]={1, sub(t,1), t, t+1}; ll cuts[8]; int nc=0; cuts[nc++]=0; ll prev=0;
  for(int i=0;i<4;i++){ ll x=cand[i]; if(x<m && prev<x){ cuts[nc++]=x; prev=x; } }
  cuts[nc++]=m; ng=0;
  for(int i=0;i+1<nc;i++){ ll a=cuts[i], b=cuts[i+1]; if(a<b){ ll s=(b-a+GSZ-1)/GSZ; for(ll p=a;p<b;){ ll e= p+s<b? p+s : b; gd1[ng]=p; gd2[ng]=e-1; ng++; p=e; } } }
}
static ll mn(ll a,ll b){ return a<b?a:b; }
static int regTU(ll t,ll j,ll i1,ll i2){ return i1<=i2 && ((i1==0&&i2==0&&1<=t) || (1<=i1&&i2<t) || (t<=i1&&i2<t+j)); }
static void envTU(ll NTv,ll r1,ll k0,ll j,ll t,ll X,ll i1,ll i2){
  if(i1<t){ dT=1; dA= (i1==0)? X : sub(NTv,r1+t)+mn(sub(i1,1)/2, sub(sub(sub(t,1),1),sub(i2,1)/2)); }
  else { dT=0; dA= sub(k0,j)+mn(sub(sub(j,1),sub(i2,t))/2, sub(sub(j,1), sub(sub(j,1),sub(i1,t))/2)); } }
static int regUU(ll t,ll j,ll k0,ll i1,ll i2){ return i1<=i2 && j<=k0 && 2<=j && ((i1==0&&i2==0) || (1<=i1&&i2<=t) || (t<i1&&i2<=sub(t+j,1))); }
static void envUU(ll NTv,ll r1,ll k0,ll j,ll t,ll Y,ll i1,ll i2){
  if(i1==0){ dT=0; dA=Y; }
  else if(i1<=t){ dT=1; dA=sub(NTv,r1+t)+mn(sub(i1,1)/2, sub(sub(t,1),sub(i2,1)/2)); }
  else { dT=0; dA=xsM(k0,j, mn(sub(sub(j,2),sub(sub(i2,1),t))/2, sub(sub(sub(j,1),1), sub(sub(j,2),sub(sub(i1,1),t))/2))); } }
static int goodW(void){ for(int g=0; g<ng; g++){ ll v=gv[g], c=0; for(int h=0;h<ng;h++) if(gv[h]<=v) c+= gd2[h]+1-gd1[h]; if(c>v) return 0; } return 1; }
static int evalgrp(ll nL,int sh,ll j,ll m,ll k0,ll D1,ll r1,ll par,ll t,ll tE,ll NTL){
  ll pen=r1+t; groupsOf(m,t);
  for(int g=0; g<ng; g++){ ll d1=gd1[g], d2=gd2[g]; int ok; int T0,T1; ll a0,a1;
    if(sh==0){ ok= regTU(t,j,d1,d2)&&regTU(t,j,d1+1,d2+1)&&(d2<t||t<=d1); if(ok){ envTU(NTL,r1,k0,j,t,par,d1,d2); T0=dT;a0=dA; envTU(NTL,r1,k0,j,t,par,d1+1,d2+1); T1=dT;a1=dA; } }
    else { ok= regUU(t,j,k0,d1,d2)&&regUU(t,j,k0,d1+1,d2+1)&&(d2<tE||tE<=d1); if(ok){ envUU(NTL,r1,k0,j,t,par,d1,d2); T0=dT;a0=dA; envUU(NTL,r1,k0,j,t,par,d1+1,d2+1); T1=dT;a1=dA; } }
    ll v=0;
    if(ok){ ull q0= T0? qT(a0):qU(a0), q1= T1? qT(a1):qU(a1);
      if(d1<tE) v=sub(lbE(nL,q0,q1),D1); else if(!T0&&!T1) v=sub(lbEv(nL,q0,q1),D1)+sub(lbT(nL,q0,q1),pen); else v=0; }
    gv[g]=v; }
  return goodW();
}
static ll lam[100000]; static int lamn;
static int good(void){ static int h[200005]; int m=lamn; for(int i=0;i<=m;i++) h[i]=0; for(int i=0;i<m;i++){ ll v=lam[i]; if(v>m) v=m; h[v]++; } ll c=0; for(int v=0;v<m;v++){ c+=h[v]; if(c>v) return 0; } return 1; }
static long evals;
static int evalopt(ll nL,int sh,ll j,ll m,ll k0,ll D1,ll r1){
  // r1, D1 already clamped
  ll NTL=(nL+3)/6; ll t=sub(m+1,j); lamn=0; evals++;
  ll tE; ll par;
  if(sh==0){
    if(!(1<=j && j<=m && j<=k0 && t+r1<=NTL)) return 0;
    ll L=lt1(nL,qU(k0-1)); if(!(1+r1<=L)) return 0; par=L-1-r1; tE=t;
  } else {
    if(!(2<=j && j<=m+1 && j<=k0 && t+r1<=NTL)) return 0;
    ll NCU=sub(N,lu1(nL,qU(k0-1))); if(!(2+NCU<=k0)) return 0; par=k0-2-NCU; tE=(t==0)?0:t+1;
  }
  if(GRP) return evalgrp(nL,sh,j,m,k0,D1,r1,par,t,tE,NTL);
  ll pen=r1+t;
  for(ll d=0; d<m; d++){
    int T0,T1; ll a0,a1;
    if(sh==0) bmTU(NTL,r1,k0,j,t,par,d); else bmUU(NTL,r1,k0,j,t,par,d); T0=dT; a0=dA;
    if(sh==0) bmTU(NTL,r1,k0,j,t,par,d+1); else bmUU(NTL,r1,k0,j,t,par,d+1); T1=dT; a1=dA;
    ull q0= T0? qT(a0):qU(a0), q1= T1? qT(a1):qU(a1);
    ll v;
    if(d<tE) v=sub(lbE(nL,q0,q1),D1);
    else if(!T0 && !T1) v=sub(lbEv(nL,q0,q1),D1)+sub(lbT(nL,q0,q1),pen);
    else v=0;
    lam[lamn++]=v;
  }
  return good();
}
static long leaves,fails; static FILE *TF; static int EMIT=0; static int lastsh,lastj; static ll curNL;
typedef struct { int ty, sh, l, r; ll j, mid, cost; ll D0,D1,r0,r1; } Node;
static Node *nodes; static int nn;
static int boxok(ll m,ll D0,ll D1,ll r0,ll r1){
  ll k0=D0+r0+1; ll D1c= D1<sub(sub(N,1),r0)?D1:sub(sub(N,1),r0); ll r1c= r1<NT?r1:NT;
  ll nE=curNL; if(6*r0-3>nE) nE=6*r0-3;
  for(ll j=1;j<=m;j++) if(evalopt(nE,0,j,m,k0,D1c,r1c)){ lastsh=0; lastj=j; return 1; }
  for(ll j=2;j<=m+1;j++) if(evalopt(nE,1,j,m,k0,D1c,r1c)){ lastsh=1; lastj=j; return 1; }
  return 0;
}
static int cover(ll m,ll D0,ll D1,ll r0,ll r1){
  int id=nn++; Node *x=&nodes[id]; x->D0=D0; x->D1=D1; x->r0=r0; x->r1=r1;
  if(N<D0+r0+1 || NT<r0){ x->ty=0; x->cost=1; return id; }
  if(boxok(m,D0,D1,r0,r1)){ leaves++; x->ty=1; x->sh=lastsh; x->j=lastj; x->cost= GRP? 40 : m+5; return id; }
  ll D1e= D1<N-1-r0?D1:N-1-r0; ll r1e= r1<NT?r1:NT;
  if(D0>=D1e && r0>=r1e){ fails++; if(fails<4) printf("  FAIL nL=%lld D=%lld r=%lld m=%lld\n",curNL,D0,r0,m); x->ty=0; x->cost=1; return id; }
  ll c; int L,R;
  if(D1e-D0 >= 4*(r1e-r0) && D1e>D0){ c=(D0+D1e)/2; L=cover(m,D0,c,r0,r1); R=cover(m,c+1,D1,r0,r1); nodes[id].ty=2; }
  else { c=(r0+r1e)/2; L=cover(m,D0,D1,r0,c); R=cover(m,D0,D1,c+1,r1); nodes[id].ty=3; }
  nodes[id].mid=c; nodes[id].l=L; nodes[id].r=R; nodes[id].cost=nodes[L].cost+nodes[R].cost+1; return id;
}
static void ser(FILE*F,int id,int *first){
  Node *x=&nodes[id]; const char*sep= *first? "" : ","; *first=0;
  if(x->ty==0) fprintf(F,"%s0",sep);
  else if(x->ty==1) fprintf(F,"%s1,%d,%lld",sep,x->sh,x->j);
  else { fprintf(F,"%s%d,%lld",sep,x->ty,x->mid); ser(F,x->l,first); ser(F,x->r,first); }
}
static ll LIM=10000; static int nchunk; static char *termbuf; static size_t termlen;
static void tappend(const char*s){ size_t k=strlen(s); memcpy(termbuf+termlen,s,k); termlen+=k; termbuf[termlen]=0; }
static void emitbox(int m,int id,ll nL,ll nH){
  Node *x=&nodes[id]; char b[256];
  if(x->cost<=LIM || x->ty<2){
    int k=nchunk++; int first=1;
    fprintf(TF,"def t%d_%d : List ℕ := [",m,k); ser(TF,id,&first); fprintf(TF,"]\n");
    fprintf(TF,"theorem b%d_%d : %s %lld %lld C %d %lld %lld %lld %lld t%d_%d = true := by decide +kernel\n",m,k,GRP?"chkBoxG":"chkBoxP",nL,nH,m,x->D0,x->D1,x->r0,x->r1,m,k);
    sprintf(b,"(%s hb b%d_%d)",GRP?"boxOK_of_chkG":"boxOK_of_chk",m,k); tappend(b); return; }
  sprintf(b,"(boxOK_split%c %lld ",x->ty==2?'D':'R',x->mid); tappend(b);
  emitbox(m,x->l,nL,nH); tappend(" "); emitbox(m,x->r,nL,nH); tappend(")");
}
static void setup(int nH){
  N=NT=0; for(int x=1;x<=nH;x++){ if(x%6==1||x%6==5) U[N++]=x; else if(x%6==3) T[NT++]=x; }
  qsort(U,N,sizeof(int),cmpx); qsort(T,NT,sizeof(int),cmpx);
  for(int a=N-1;a>=0;a--){ ull v=qx[U[a]]; QU[a]= (a==N-1||v<QU[a+1])? v : QU[a+1]; }
  for(int a=NT-1;a>=0;a--){ ull v=qx[T[a]]; QT[a]= (a==NT-1||v<QT[a+1])? v : QT[a+1]; }
  W=0; { i128 p=1; while(W<11 && p*Lp[W]<=nH){ p*=Lp[W]; W++; } }
  W2=0; while(W2<11 && split(nH,W2+1)) W2++;
}
static void packed(FILE*F,const char*name,ull *v,int len){
  // 40 bits per entry, entry i at bit 40*i
  fprintf(F,"def %s : ℕ := 0x",name); if(len==0){ fprintf(F,"0\n"); return; }
  for(int i=len-1;i>=0;i--) fprintf(F,"%010llx",v[i]); fprintf(F,"\n");
}
int main(int argc,char**argv){
  P2K=((i128)1)<<64; nodes=malloc(sizeof(Node)*4000000); termbuf=malloc(1<<24); if(getenv("LIM")) LIM=atoll(getenv("LIM")); GRP= getenv("GRP")!=NULL;
  U=malloc(sizeof(int)*MAXN); T=malloc(sizeof(int)*MAXN); QU=malloc(sizeof(ull)*MAXN); QT=malloc(sizeof(ull)*MAXN); qx=malloc(sizeof(ull)*(MAXN+1));
  int scan = !strcmp(argv[1],"-scan");
  int nlo=atoi(argv[1+scan]), nhi=atoi(argv[2+scan]); int DELTA= scan? atoi(argv[4]) : nhi-nlo+1;
  int top=nhi; for(int x=1;x<=top;x++){ ll A,B; rhoAB(x,&A,&B); qx[x]=(ull)(((i128)A<<KB)/B); }
  for(int nL=nlo; nL<=nhi; nL+=DELTA){
    int nH=nL+DELTA-1; if(nH>nhi) nH=nhi;
    setup(nH); nLg=nL; nHg=nH;
    char fn[512]; EMIT=(!scan && argc>3);
    const char *mod = argc>4? argv[4] : "X";
    if(EMIT){ sprintf(fn,"%s/%s.lean",argv[3],mod); TF=fopen(fn,"w");
      fprintf(TF,GRP?"import Erdos883.CnPGroup\n":"import Erdos883.CnPCheck\n");fprintf(TF,"\n/-! Mode-P certificate for all n in [%d, %d] (generated by scripts/cnp_gen.c). -/\n\nset_option maxRecDepth 100000\n\nnamespace Erdos883.CnP.%s\n\nopen Erdos883.Cn\n\n",nL,nH,mod);
      fprintf(TF,"def uL : List ℕ := ["); for(int i=0;i<N;i++) fprintf(TF,"%s%d",i?",":"",U[i]); fprintf(TF,"]\n");
      fprintf(TF,"def tL : List ℕ := ["); for(int i=0;i<NT;i++) fprintf(TF,"%s%d",i?",":"",T[i]); fprintf(TF,"]\n");
      packed(TF,"QU",QU,N); packed(TF,"QT",QT,NT);
    }
    leaves=fails=evals=0;
    int Mq=nH/6; int TOP = getenv("TOP")!=NULL;
    if(EMIT){ fprintf(TF,"\ndef C : CertP := ⟨uL, tL, QU, QT, %d, %d, []⟩\n\n",W,W2);
      fprintf(TF,"theorem hb : baseP %d C = true := by decide +kernel\n\n",nH); }
    for(int m=(TOP?Mq:1);m<=Mq;m++){
      curNL = nL>6*m? nL : 6*m; nn=0;
      int root=cover(m,0,N,0,NT);
      if(EMIT){ nchunk=0; termlen=0; termbuf[0]=0; emitbox(m,root,nL,nH);
        fprintf(TF,"theorem s%d : ∀ n, %d ≤ n → n ≤ %d → 6 * %d ≤ n → ∀ A : Finset ℕ, A ⊆ Finset.Icc 1 n → f n < A.card →\n    HasCycle A (2 * %d + 1) :=\n  statement_of_boxOK hb %s\n\n",m,nL,nH,m,m,termbuf); }
    }
    printf("[%d,%d] N=%d NT=%d W=%d W2=%d q=%d %s fails=%ld leaves=%ld evals=%ld\n",nL,nH,N,NT,W,W2,Mq,fails?"FAIL":"PASS",fails,leaves,evals); fflush(stdout);
    if(EMIT){
      if(TOP){
        fprintf(TF,"/-- The statement at `n = %d` for the top `m = %d`. -/\ntheorem top : ∀ A : Finset ℕ, A ⊆ Finset.Icc 1 %d → f %d < A.card → HasCycle A (2 * %d + 1) :=\n  fun A hA hc => s%d %d le_rfl le_rfl (by norm_num) A hA hc\n\n",nH,Mq,nH,nH,Mq,Mq,nH);
      } else {
        fprintf(TF,"theorem statement : ∀ n, %d ≤ n → n ≤ %d → ∀ A : Finset ℕ, A ⊆ Finset.Icc 1 n → f n < A.card →\n    ∀ m, 1 ≤ m → m ≤ n / 6 → HasCycle A (2 * m + 1) :=\n  statement_of_ms (by\n    intro m h1 h2\n    have h3 : m ≤ %d := by omega\n    interval_cases m\n",nL,nH,Mq);
        for(int m=1;m<=Mq;m++) fprintf(TF,"    · exact s%d\n",m);
        fprintf(TF,"    )\n\n");
      }
      fprintf(TF,"end Erdos883.CnP.%s\n",mod);
      fclose(TF);
    }
  }
}
