// L13: derived from L10's cnp_gen.c (leaf search unchanged), new output formats for the
// chunked / shared base of Erdos883/CnP2Base.lean.
// usage: cnp2_gen base H outdir modname [CH]       base module for [1,H] (chunks of CH entries)
//        cnp2_gen iv nL nH H basemod outdir modname  interval certificate [nL,nH] on base H (GRP=1: grouped)
//        cnp2_gen scan nL nH H                      leaf statistics only for [nL,nH] on base H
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
static int LU, LT; // table lengths (at the base H)
static ull qU(ll a){ return (a>=0&&a<LU)?QU[a]:0; }
static ull qT(ll a){ return (a>=0&&a<LT)?QT[a]:0; }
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
static char hdr[512];
static void emitbox(int m,int id,ll nL,ll nH){
  Node *x=&nodes[id]; char b[256];
  if(x->cost<=LIM || x->ty<2){
    int k=nchunk++; int first=1;
    fprintf(TF,"def t%d_%d : List ℕ := [",m,k); ser(TF,id,&first); fprintf(TF,"]\n");
    fprintf(TF,"theorem b%d_%d : %s %s %d %lld %lld %lld %lld t%d_%d = true := by decide +kernel\n",m,k,GRP?"chkBoxG2":"chkBoxP2",hdr,m,x->D0,x->D1,x->r0,x->r1,m,k);
    sprintf(b,"(%s hb b%d_%d)",GRP?"boxOK_of_chkG2":"boxOK_of_chkP2",m,k); tappend(b); return; }
  sprintf(b,"(boxOK_split%c %lld ",x->ty==2?'D':'R',x->mid); tappend(b);
  emitbox(m,x->l,nL,nH); tappend(" "); emitbox(m,x->r,nL,nH); tappend(")");
}
static void setup(int H){
  N=NT=0; for(int x=1;x<=H;x++){ if(x%6==1||x%6==5) U[N++]=x; else if(x%6==3) T[NT++]=x; }
  qsort(U,N,sizeof(int),cmpx); qsort(T,NT,sizeof(int),cmpx);
  for(int a=N-1;a>=0;a--){ ull v=qx[U[a]]; QU[a]= (a==N-1||v<QU[a+1])? v : QU[a+1]; }
  for(int a=NT-1;a>=0;a--){ ull v=qx[T[a]]; QT[a]= (a==NT-1||v<QT[a+1])? v : QT[a+1]; }
  LU=N; LT=NT;
  W=0; { i128 p=1; while(W<11 && p*Lp[W]<=H){ p*=Lp[W]; W++; } }
  W2=0; while(W2<11 && split(H,W2+1)) W2++;
}
static char *hexbuf;
// emit hex string h (most significant first) as a literal, split into 4000-digit pieces (packL 16000)
static void emithex(FILE*F,const char*name,const char*h){
  int L=strlen(h); while(L>1 && h[0]=='0'){ h++; L--; }
  fprintf(F,"def %s : ℕ := ",name);
  if(L<=4000){ fprintf(F,"0x%s\n",h); return; }
  fprintf(F,"packL 16000 [");
  int first=1;
  for(int end=L; end>0; end-=4000){ int st= end-4000>0? end-4000:0; if(!first) fprintf(F,",\n  "); first=0; fprintf(F,"0x%.*s",end-st,h+st); }
  fprintf(F,"]\n");
}
static void packed(FILE*F,const char*name,ull *v,int len){
  if(len==0){ fprintf(F,"def %s : ℕ := 0\n",name); return; }
  char *p=hexbuf; for(int i=len-1;i>=0;i--){ sprintf(p,"%010llx",v[i]); p+=10; } *p=0; emithex(F,name,hexbuf);
}
static void packed20(FILE*F,const char*name,int *v,int len){
  if(len==0){ fprintf(F,"def %s : ℕ := 0\n",name); return; }
  char *p=hexbuf; for(int i=len-1;i>=0;i--){ sprintf(p,"%05x",v[i]); p+=5; } *p=0; emithex(F,name,hexbuf);
}
static unsigned char *bits; // bitset over [0,H]
static void bitset(FILE*F,const char*name,int H){
  int top=-1; for(int x=H;x>=0;x--) if(bits[x]){ top=x; break; }
  if(top<0){ fprintf(F,"def %s : ℕ := 0\n",name); return; }
  int nd=top/4; char *p=hexbuf;
  for(int d=nd; d>=0; d--){ int v=0; for(int b=3;b>=0;b--){ int x=4*d+b; v=v*2+((x<=H&&bits[x])?1:0);} *p++="0123456789abcdef"[v]; }
  *p=0; emithex(F,name,hexbuf);
}
static ll cntU(ll n){ return n - n/2 - n/3 + n/6; }
// base layout: <mod>D (data), <mod>C<j> (chunk checks, GF chunks per file), <mod> (chain + ok)
static int nCfiles; static FILE *CF; static int inCF; static int GF=8; static char gmod[128], gdir[256];
static FILE *DF, *MF;
static void newC(void){
  if(CF){ fprintf(CF,"end Erdos883.CnP2.%s\n",gmod); fclose(CF); }
  char fn[600]; sprintf(fn,"%s/%sC%d.lean",gdir,gmod,nCfiles);
  CF=fopen(fn,"w"); inCF=0;
  fprintf(CF,"import Erdos883.CnP2Certs.%sD\n\n/-! Chunk checks %d of the base `%s` (agent L13, scripts/cnp2_gen.c). -/\n\nset_option maxRecDepth 100000\n\nnamespace Erdos883.CnP2.%s\n\nopen Erdos883.Cn Erdos883.CnP Erdos883.CnP2\n\n",gmod,nCfiles,gmod,gmod);
  fprintf(MF,"import Erdos883.CnP2Certs.%sC%d\n",gmod,nCfiles);
  nCfiles++;
}
static char chain[1<<20]; static size_t chainlen;
static void emit_list(const char*cls,const char*pr,const char*Q,int *L,int len,int H,int CH){
  memset(bits,0,H+1); int off=0, k=0; char prev[64]="pref_nil", an[64], aprev[64]="0", b[1024];
  while(off<len){
    int l= len-off<CH? len-off : CH;
    char pn[64]; sprintf(pn,"P%s%d",cls,k); packed20(DF,pn,L+off,l);
    for(int i=0;i<l;i++) bits[L[off+i]]=1;
    sprintf(an,"A%s%d",cls,k+1); bitset(DF,an,H);
    if(!CF || inCF>=GF) newC();
    fprintf(CF,"theorem c%s%d : chunkOK %d %s %s %d %d %s %s %s = true := by decide +kernel\n",cls,k,H,pr,Q,off,l,pn,aprev,an); inCF++;
    sprintf(b,"theorem p%s%d : PrefE %d %s %s %d %s := pref_step %s c%s%d\n",cls,k+1,H,pr,Q,off+l,an,prev,cls,k);
    memcpy(chain+chainlen,b,strlen(b)); chainlen+=strlen(b); chain[chainlen]=0;
    sprintf(prev,"p%s%d",cls,k+1); strcpy(aprev,an); off+=l; k++;
  }
}
static void join(FILE*F,int a,int b){
  if(a==b){ fprintf(F,"(stmtR_one s%d)",a); return; }
  int c=(a+b)/2; fprintf(F,"(stmtR_join (c := %d) ",c); join(F,a,c); fprintf(F," "); join(F,c+1,b); fprintf(F,")");
}
int main(int argc,char**argv){
  P2K=((i128)1)<<64; nodes=malloc(sizeof(Node)*4000000); termbuf=malloc(1<<24); if(getenv("LIM")) LIM=atoll(getenv("LIM")); GRP= getenv("GRP")!=NULL;
  U=malloc(sizeof(int)*MAXN); T=malloc(sizeof(int)*MAXN); QU=malloc(sizeof(ull)*MAXN); QT=malloc(sizeof(ull)*MAXN); qx=malloc(sizeof(ull)*(MAXN+1));
  bits=malloc(MAXN+8); hexbuf=malloc(16*MAXN+64);
  const char *mode=argv[1];
  if(!strcmp(mode,"base")){
    int H=atoi(argv[2]); const char*od=argv[3],*mod=argv[4]; int CH= argc>5? atoi(argv[5]) : 1000; if(argc>6) GF=atoi(argv[6]);
    strcpy(gmod,mod); strcpy(gdir,od);
    for(int x=1;x<=H;x++){ ll A,B; rhoAB(x,&A,&B); qx[x]=(ull)(((i128)A<<KB)/B); }
    setup(H);
    char fn[600]; sprintf(fn,"%s/%sD.lean",od,mod); DF=fopen(fn,"w");
    sprintf(fn,"%s/%s.lean",od,mod); MF=fopen(fn,"w");
    fprintf(DF,"import Erdos883.CnP2Base\n\n/-! Mode-P base data for `[1, %d]` (agent L13, generated by scripts/cnp2_gen.c): `ρ` threshold\ntables, rank lists in packed chunks of %d, bitset checkpoints. -/\n\nnamespace Erdos883.CnP2.%s\n\nopen Erdos883.CnP2\n\n",H,CH,mod);
    packed(DF,"QU",QU,N); packed(DF,"QT",QT,NT); fprintf(DF,"\n");
    chainlen=0; chain[0]=0;
    emit_list("U","pU","QU",U,N,H,CH);
    emit_list("T","pT","QT",T,NT,H,CH);
    fprintf(CF,"end Erdos883.CnP2.%s\n",mod); fclose(CF);
    fprintf(DF,"\nend Erdos883.CnP2.%s\n",mod); fclose(DF);
    int ku=(N+CH-1)/CH, kt=(NT+CH-1)/CH;
    fprintf(MF,"\n/-! Mode-P base for `[1, %d]` (agent L13): the chunk checks chained into `BaseOK`.\n`N = %d`, `NT = %d`, `W = %d`, `W2 = %d`. -/\n\nnamespace Erdos883.CnP2.%s\n\nopen Erdos883.Cn Erdos883.CnP Erdos883.CnP2\n\n%s\n",H,N,NT,W,W2,mod,chain);
    fprintf(MF,"theorem ok : BaseOK %d %d %d %d QU QT :=\n  baseOK_of pU%d pT%d (by decide) (by decide) (by decide +kernel)\n\nend Erdos883.CnP2.%s\n",H,N,W,W2,ku,kt,mod);
    fclose(MF);
    printf("base H=%d N=%d NT=%d W=%d W2=%d chunks=%d+%d files=%d\n",H,N,NT,W,W2,ku,kt,nCfiles);
    return 0;
  }
  // iv / scan
  int nL=atoi(argv[2]), nH=atoi(argv[3]), H=atoi(argv[4]);
  int emit=!strcmp(mode,"iv");
  long PLEAVES= getenv("PLEAVES")? atol(getenv("PLEAVES")) : 3000; // leaves per part file
  for(int x=1;x<=H;x++){ ll A,B; rhoAB(x,&A,&B); qx[x]=(ull)(((i128)A<<KB)/B); }
  setup(H); N=(int)cntU(nH); NT=(nH+3)/6;
  int WH=W, W2H=W2; // omega data of the base; leaves use the (smaller or equal) data at nH
  W=0; { i128 p=1; while(W<11 && p*Lp[W]<=nH){ p*=Lp[W]; W++; } }
  W2=0; while(W2<11 && split(nH,W2+1)) W2++;
  const char *bmod= emit? argv[5] : "", *od= emit? argv[6]:"", *mod= emit? argv[7]:"";
  sprintf(hdr,"%d %d %d %d %d %s.QU %s.QT",nL,nH,N,W,W2,bmod,bmod);
  leaves=fails=evals=0; int Mq=nH/6;
  int npart=0, pa=1; long pleaves=0; int pend[4096], pst[4096]; char fn[600];
  for(int m=1;m<=Mq;m++){
    curNL = nL>6*m? nL : 6*m; nn=0;
    long l0=leaves;
    int root=cover(m,0,N,0,NT);
    if(getenv("PERM") && (m<=3 || m%200==0)) printf("  m=%d leaves=%ld\n",m,leaves-l0);
    if(emit){
      if(!TF){ sprintf(fn,"%s/%sP%d.lean",od,mod,npart); TF=fopen(fn,"w"); pa=m; pleaves=0;
        fprintf(TF,"import Erdos883.CnP2Certs.%s\n\n/-! Part %d of the mode-P certificate for all n in [%d, %d] on the shared base `%s`\n(agent L13, generated by scripts/cnp2_gen.c; leaves: L10's %s). -/\n\nset_option maxRecDepth 100000\n\nnamespace Erdos883.CnP2.%sP%d\n\nopen Erdos883.Cn Erdos883.CnP Erdos883.CnP2\n\n",bmod,npart,nL,nH,bmod,GRP?"chkTG":"chkTP",mod,npart);
        if(nH==H) fprintf(TF,"theorem hb : BaseOK %d %d %d %d %s.QU %s.QT := %s.ok\n\n",nH,N,W,W2,bmod,bmod,bmod);
        else if(W==WH && W2==W2H) fprintf(TF,"theorem hb : BaseOK %d %d %d %d %s.QU %s.QT := baseOK_restrict %s.ok (by norm_num)\n\n",nH,N,W,W2,bmod,bmod,bmod);
        else fprintf(TF,"theorem hb : BaseOK %d %d %d %d %s.QU %s.QT :=\n  baseOK_omega (baseOK_restrict %s.ok (by norm_num)) (by decide +kernel)\n\n",nH,N,W,W2,bmod,bmod,bmod);
      }
      nchunk=0; termlen=0; termbuf[0]=0; emitbox(m,root,nL,nH);
      fprintf(TF,"theorem s%d : StmtM %d %d %d :=\n  statement_of_boxOK2 hb %s\n\n",m,nL,nH,m,termbuf);
      pleaves+=leaves-l0;
      if(pleaves>=PLEAVES || m==Mq){
        fprintf(TF,"theorem part : StmtR %d %d %d %d :=\n  ",nL,nH,pa,m); join(TF,pa,m); fprintf(TF,"\n\nend Erdos883.CnP2.%sP%d\n",mod,npart);
        fclose(TF); TF=NULL; pst[npart]=pa; pend[npart]=m; npart++;
      }
    }
  }
  printf("[%d,%d] base H=%d N=%d NT=%d W=%d W2=%d q=%d %s fails=%ld leaves=%ld evals=%ld parts=%d\n",nL,nH,H,N,NT,W,W2,Mq,fails?"FAIL":"PASS",fails,leaves,evals,npart); fflush(stdout);
  if(emit){
    sprintf(fn,"%s/%s.lean",od,mod); TF=fopen(fn,"w");
    for(int k=0;k<npart;k++) fprintf(TF,"import Erdos883.CnP2Certs.%sP%d\n",mod,k);
    fprintf(TF,"\n/-! Mode-P certificate for all n in [%d, %d] on the shared base `%s` (agent L13): the %d parts\n(m-ranges) joined. -/\n\nnamespace Erdos883.CnP2.%s\n\nopen Erdos883.Cn Erdos883.CnP Erdos883.CnP2\n\n",nL,nH,bmod,npart,mod);
    fprintf(TF,"theorem allm : StmtR %d %d 1 %d :=\n  ",nL,nH,Mq);
    // left-nested joins of the parts
    for(int k=npart-1;k>=1;k--) fprintf(TF,"stmtR_join (c := %d) (",pend[k-1]);
    fprintf(TF,"%sP0.part",mod);
    for(int k=1;k<npart;k++) fprintf(TF,") %sP%d.part",mod,k);
    fprintf(TF,"\n\ntheorem statement : ∀ n, %d ≤ n → n ≤ %d → ∀ A : Finset ℕ, A ⊆ Finset.Icc 1 n → f n < A.card →\n    ∀ m, 1 ≤ m → m ≤ n / 6 → HasCycle A (2 * m + 1) :=\n  statement_of_stmtR allm\n\nend Erdos883.CnP2.%s\n",nL,nH,mod);
    fclose(TF);
  }
  return fails?1:0;
}
