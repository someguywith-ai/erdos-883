// L6 prototype: simplified C(n) with separable (1D) pool bounds, single-m boxes over (D,r).
// usage: cn_proto nlo nhi
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
typedef long long ll;
static int n,N,NT,NE,NEV,Mq;
static int U[4000],T[2000];
static double rho[20000];
static int hEvU[4000],hTU[4000],hEU[4000],ncTU[4000],ncUU[4000],hET[2000];
static int HEv[4001],HT[4001],HEu[4001],NCT[4001],NCU[4001],HE[2001]; // suffix max over 0-based rank >= a
static int gcd(int a,int b){while(b){int t=a%b;a=b;b=t;}return a;}
static int cmp(const void*a,const void*b){int x=*(int*)a,y=*(int*)b; if(rho[x]<rho[y])return -1; if(rho[x]>rho[y])return 1; return x<y?-1:x>y;}
static int lam[4000],lamn;
static int good(void){ static int h[8000]; for(int i=0;i<=lamn;i++)h[i]=0; for(int i=0;i<lamn;i++){int v=lam[i]; if(v<=0) return 0; if(v>lamn)v=lamn; h[v]++;} int c=0; for(int v=1;v<=lamn;v++){c+=h[v]; if(c>v) return 0;} return 1;}
static inline int pos(int x){return x>0?x:0;}
static int il(int *x,int L,int p){ return (p%2==0)? x[L-1-p/2] : x[p/2]; }
static int xs[4000],cs[4000];
static int RELAXX=0;
// option eval: shape 0 TU,1 UU,2 UU0
static int evalopt(int shape,int j,int m,int k0,int D1,int r1){
  int t=m+1-j; lamn=0;
  if(shape==0){
    if(j<1||t<1||j>k0||t>NT-r1) return 0;
    int X=NT-1-r1-NCT[k0-1]; if(X<0) return 0;
    for(int i=0;i<j;i++) xs[i]=k0-j+i;
    int b[4000]; for(int p=0;p<j;p++) b[p]=il(xs,j,p);
    for(int p=0;p+1<j;p++){int a=b[p],c=b[p+1]; {lam[lamn]=pos(NEV-D1-HEv[a]-HEv[c])+pos(NT-r1-t-HT[a]-HT[c]); if(lam[lamn++]<=0) return 0;}}
    int c[4000]; c[0]=X; for(int i=0;i<t-1;i++) xs[i]=NT-r1-t+i; for(int p=0;p<t-1;p++) c[p+1]=il(xs,t-1,p);
    for(int p=0;p+1<t;p++) {lam[lamn]=NE-D1-HE[c[p]]-HE[c[p+1]]; if(lam[lamn++]<=0) return 0;}
    {lam[lamn]=NE-D1-HE[c[t-1]]-HEu[b[j-1]]; if(lam[lamn++]<=0) return 0;}
  } else if(shape==1){
    if(j<2||t<1||j>k0||t>NT-r1) return 0;
    int Y=k0-2-NCU[k0-1]; if(Y<0) return 0;
    int L=j-1; for(int i=0;i<j-2;i++) xs[i]=k0-j+i; xs[j-2]=k0-1;
    int b[4000]; for(int p=0;p<L;p++) b[p]=il(xs,L,p);
    for(int p=0;p+1<L;p++){int a=b[p],c=b[p+1]; {lam[lamn]=pos(NEV-D1-HEv[a]-HEv[c])+pos(NT-r1-t-HT[a]-HT[c]); if(lam[lamn++]<=0) return 0;}}
    int c[4000]; for(int i=0;i<t;i++) xs[i]=NT-r1-t+i; for(int p=0;p<t;p++) c[p]=il(xs,t,p);
    {lam[lamn]=NE-D1-HEu[Y]-HE[c[0]]; if(lam[lamn++]<=0) return 0;}
    for(int p=0;p+1<t;p++) {lam[lamn]=NE-D1-HE[c[p]]-HE[c[p+1]]; if(lam[lamn++]<=0) return 0;}
    {lam[lamn]=NE-D1-HE[c[t-1]]-HEu[b[L-1]]; if(lam[lamn++]<=0) return 0;}
  } else {
    if(j!=m+1||j>k0) return 0;
    int Y=k0-2-NCU[k0-1]; if(Y<0) return 0;
    int L=j-1; for(int i=0;i<j-2;i++) xs[i]=k0-j+i; xs[j-2]=k0-1;
    int b[4000]; for(int p=0;p<L;p++) b[p]=il(xs,L,p); b[L]=Y;
    for(int p=0;p<L;p++){int a=b[p],c=b[p+1]; {lam[lamn]=pos(NEV-D1-HEv[a]-HEv[c])+pos(NT-r1-HT[a]-HT[c]); if(lam[lamn++]<=0) return 0;}}
  }
  return good();
}
static void emitBT(FILE*F,int *v,int len){
  if(len==0){ fprintf(F,".nil"); return; }
  int L[4000],R[4000],nl=0,nr=0; for(int i=1;i<len;i++){ if(i%2==1) L[nl++]=v[i]; else R[nr++]=v[i]; }
  fprintf(F,"(.node "); emitBT(F,L,nl); fprintf(F," %d ",v[0]); emitBT(F,R,nr); fprintf(F,")"); }
static long leaves,fails,evals;
static FILE *TF; static int lastsh,lastj; static int EMIT=0;
#define EM(...) do{ if(EMIT) fprintf(TF,__VA_ARGS__);}while(0)
static int MAXD=1<<30;
static int hintS=-1,hintJ=-1,hintM=-1;
static int useHint=-1, useBC=-1;
#define BSZ (1<<22)
static unsigned long long bkey[BSZ]; static unsigned char bres[BSZ]; static unsigned char bsh[BSZ]; static short bj[BSZ];
static int boxok0(int k0,int D1,int r1,int m){
  if(useHint && hintM==m && hintS>=0){ evals++; if(evalopt(hintS,hintJ,m,k0,D1,r1)){ lastsh=(hintS==0?0:1); lastj=hintJ; return 1;} }
  for(int shape=0;shape<3;shape++) for(int j=(shape==2?m+1:1);j<=m+1;j++){ evals++; if(evalopt(shape,j,m,k0,D1,r1)){ lastsh=(shape==0?0:1); lastj=j; hintS=shape; hintJ=j; hintM=m; return 1;} }
  return 0;
}
static int boxok(int D0,int D1,int r0,int r1,int m){
  int k0=D0+r0+1;
  if(useHint<0){ useHint=getenv("HINT")!=0; useBC=getenv("BCACHE")!=0; }
  if(!useBC) return boxok0(k0,D1,r1,m);
  unsigned long long k=((unsigned long long)(k0+1)<<40)|((unsigned long long)(D1+1)<<20)|(unsigned long long)(r1+1);
  unsigned long long h=(k*0x9E3779B97F4A7C15ULL)>>42;
  while(bkey[h]){ if(bkey[h]==k){ if(bres[h]){ lastsh=bsh[h]; lastj=bj[h]; } return bres[h]; } h=(h+1)&(BSZ-1); }
  int r=boxok0(k0,D1,r1,m);
  bkey[h]=k; bres[h]=r; if(r){ bsh[h]=lastsh; bj[h]=lastj; }
  return r;
}
static long wleaves; static int MCUR;
static int SPLIT=0;
// ---- SPLIT=2: exact best-of-candidates search with memo (cost = number of leaves) ----
#define HSZ (1<<22)
static unsigned long long hkey[HSZ]; static int hval[HSZ]; static int hch[HSZ]; static int hm_m=-1;
static int hget(unsigned long long k,int *ch){ unsigned long long h=(k*0x9E3779B97F4A7C15ULL)>>42; while(hkey[h]){ if(hkey[h]==k){*ch=hch[h]; return hval[h];} h=(h+1)&(HSZ-1);} return -1; }
static void hput(unsigned long long k,int v,int ch){ unsigned long long h=(k*0x9E3779B97F4A7C15ULL)>>42; while(hkey[h]&&hkey[h]!=k) h=(h+1)&(HSZ-1); hkey[h]=k; hval[h]=v; hch[h]=ch; }
static int gsplitD(int D0,int D1,int r0,int r1,int m){ if(D1<=D0) return -1; int lo=D0,hi=D1-1; if(!boxok(D0,lo,r0,r1,m)) return -1; while(lo<hi){int c=(lo+hi+1)/2; if(boxok(D0,c,r0,r1,m)) lo=c; else hi=c-1;} return lo; }
static int gsplitR(int D0,int D1,int r0,int r1,int m){ if(r1<=r0) return -1; int lo=r0,hi=r1-1; if(!boxok(D0,D1,r0,lo,m)) return -1; while(lo<hi){int c=(lo+hi+1)/2; if(boxok(D0,D1,r0,c,m)) lo=c; else hi=c-1;} return lo; }
static int bestc(int D0,int D1,int r0,int r1,int m,int *choice){
  if(r1>NT) r1=NT; if(D1>N-1-r0) D1=N-1-r0;
  if(r0>NT || D0+r0+1>N) { *choice=0; return 0; }
  unsigned long long k=((unsigned long long)D0<<48)|((unsigned long long)D1<<32)|((unsigned long long)r0<<16)|(unsigned long long)r1|(1ULL<<63);
  int ch; int v=hget(k,&ch); if(v>=0){ *choice=ch; return v; }
  if(boxok(D0,D1,r0,r1,m)){ hput(k,1,1); *choice=1; return 1; }
  if(D0==D1&&r0==r1){ hput(k,1000000,9); *choice=9; return 1000000; }
  int best=1<<30, bch=0, c, t;
  // candidates: 2|c (D split at c), 3|c (r split at c); encoded as ch = 2 + 2*c or 3 + 2*c ... store as (type, c)
  int cand[6][2]; int nc=0;
  if((c=gsplitD(D0,D1,r0,r1,m))>=0){cand[nc][0]=2;cand[nc][1]=c;nc++;}
  if((c=gsplitR(D0,D1,r0,r1,m))>=0){cand[nc][0]=3;cand[nc][1]=c;nc++;}
  if(D1>D0){cand[nc][0]=2;cand[nc][1]=(D0+D1)/2;nc++;}
  if(r1>r0){cand[nc][0]=3;cand[nc][1]=(r0+r1)/2;nc++;}
  for(int i=0;i<nc;i++){ int dummy; c=cand[i][1];
    if(cand[i][0]==2) t=bestc(D0,c,r0,r1,m,&dummy)+bestc(c+1,D1,r0,r1,m,&dummy);
    else t=bestc(D0,D1,r0,c,m,&dummy)+bestc(D0,D1,c+1,r1,m,&dummy);
    if(t<best){best=t; bch=cand[i][0]+4*c;} }
  hput(k,best,bch); *choice=bch; return best;
}
static void cover2(int D0,int D1,int r0,int r1,int m){
  if(r1>NT) r1=NT; if(D1>N-1-r0) D1=N-1-r0;
  if(r0>NT || D0+r0+1>N) { EM("0,"); return; }
  int ch; bestc(D0,D1,r0,r1,m,&ch);
  if(ch==1){ boxok(D0,D1,r0,r1,m); leaves++; wleaves+=m; EM("1,%d,%d,",lastsh,lastj); return; }
  if(ch==9){ fails++; return; }
  int ty=ch%4, c=ch/4;
  if(ty==2){ EM("2,%d,",c); cover2(D0,c,r0,r1,m); cover2(c+1,D1,r0,r1,m); }
  else { EM("3,%d,",c); cover2(D0,D1,r0,c,m); cover2(D0,D1,c+1,r1,m); }
}
static void cover(int D0,int D1,int r0,int r1,int m){
  if(SPLIT==2){ memset(hkey,0,sizeof(hkey)); if(useBC>0 || getenv("BCACHE")) memset(bkey,0,sizeof(bkey)); cover2(D0,D1,r0,r1,m); return; }
  if(r1>NT) r1=NT; if(D1>N-1-r0) D1=N-1-r0;
  if(r0>NT || D0+r0+1>N) { EM("0,"); return; }
  if(r0>r1||D0>D1) { fprintf(stderr,"unexpected empty\n"); exit(1); }
  if(boxok(D0,D1,r0,r1,m)){leaves++; wleaves+=m; EM("1,%d,%d,",lastsh,lastj); return;}
  if(D0==D1&&r0==r1){ fails++; if(fails<5) printf("  FAIL n=%d D=%d r=%d m=%d\n",n,D0,r0,m); return; }
  if(SPLIT==1){
    // greedy: largest feasible lower part in each direction (feasibility is monotone in the upper corner)
    int bd=-1, br=-1;
    if(D1>D0){ int lo=D0,hi=D1-1; if(boxok(D0,lo,r0,r1,m)){ while(lo<hi){int c=(lo+hi+1)/2; if(boxok(D0,c,r0,r1,m)) lo=c; else hi=c-1;} bd=lo; } }
    if(r1>r0){ int lo=r0,hi=r1-1; if(boxok(D0,D1,r0,lo,m)){ while(lo<hi){int c=(lo+hi+1)/2; if(boxok(D0,D1,r0,c,m)) lo=c; else hi=c-1;} br=lo; } }
    double fd = bd>=0 ? (double)(bd-D0+1)/(D1-D0+1) : -1, fr = br>=0 ? (double)(br-r0+1)/(r1-r0+1) : -1;
    if(fd>=0.25 || fr>=0.25){
      if(fd>=fr){ EM("2,%d,",bd); cover(D0,bd,r0,r1,m); cover(bd+1,D1,r0,r1,m); }
      else { EM("3,%d,",br); cover(D0,D1,r0,br,m); cover(D0,D1,br+1,r1,m); }
      return;
    }
  }
  if((D1-D0) >= 4*(r1-r0)){ int c=(D0+D1)/2; EM("2,%d,",c); cover(D0,c,r0,r1,m); cover(c+1,D1,r0,r1,m); }
  else { int c=(r0+r1)/2; EM("3,%d,",c); cover(D0,D1,r0,c,m); cover(D0,D1,c+1,r1,m); }
}
int main(int argc,char**argv){
  int nlo=atoi(argv[1]),nhi=atoi(argv[2]);
  for(int x=1;x<20000;x++){ double r=1; int y=x; for(int p=5;p<=y;p++) if(y%p==0){ int isp=1; for(int q=2;q*q<=p;q++) if(p%q==0) isp=0; if(isp){ r*=1.0-1.0/p; while(y%p==0) y/=p; } } rho[x]=r; }
  for(n=nlo;n<=nhi;n++){
    N=NT=0; for(int x=1;x<=n;x++){ if(x%6==1||x%6==5) U[N++]=x; else if(x%6==3) T[NT++]=x; }
    NEV=n/2; NE=n/2-n/6; Mq=n/6;
    qsort(U,N,sizeof(int),cmp); qsort(T,NT,sizeof(int),cmp);
    for(int i=0;i<N;i++){ int u=U[i]; hEvU[i]=hTU[i]=hEU[i]=ncUU[i]=0;
      for(int x=1;x<=n;x++) if(gcd(x,u)>1){ if(x%2==0) hEvU[i]++; if(x%6==3) hTU[i]++; if(x%6==2||x%6==4) hEU[i]++; if((x%6==1||x%6==5)&&x!=u) ncUU[i]++; } ncTU[i]=hTU[i]; }
    for(int i=0;i<NT;i++){ int u=T[i]; hET[i]=0; for(int x=1;x<=n;x++) if((x%6==2||x%6==4)&&gcd(x,u)>1) hET[i]++; }
    if(getenv("UB")){ // union-bound tables over the prime factors (>= 5) of each element
      for(int i=0;i<N;i++){ int u=U[i],y=u; hEvU[i]=hTU[i]=hEU[i]=ncUU[i]=0;
        for(int p=5;p<=y;p++) if(y%p==0){ while(y%p==0) y/=p;
          hEvU[i]+=n/(2*p); hTU[i]+=n/(3*p)-n/(6*p); hEU[i]+=n/(2*p)-n/(6*p); ncUU[i]+=n/p-n/(2*p)-n/(3*p)+n/(6*p)-1; }
        ncTU[i]=hTU[i]; }
      for(int i=0;i<NT;i++){ int y=T[i]/3; hET[i]=0; while(y%3==0) y/=3;
        for(int p=5;p<=y;p++) if(y%p==0){ while(y%p==0) y/=p; hET[i]+=n/(2*p)-n/(6*p); } }
    }
    HEv[N]=HT[N]=HEu[N]=NCT[N]=NCU[N]=0; for(int a=N-1;a>=0;a--){
      #define SM(A,B) A[a]= (B[a]>A[a+1]?B[a]:A[a+1]);
      SM(HEv,hEvU) SM(HT,hTU) SM(HEu,hEU) SM(NCT,ncTU) SM(NCU,ncUU) }
    HE[NT]=0; for(int a=NT-1;a>=0;a--) HE[a]= hET[a]>HE[a+1]?hET[a]:HE[a+1];
    leaves=fails=evals=0; wleaves=0; SPLIT=getenv("SPLIT")?atoi(getenv("SPLIT")):0;
    char fn[512]; EMIT=(argc>3);
    int TOP=0, isprime=1; for(int d=2;d*d<=n;d++) if(n%d==0) isprime=0;
    if(getenv("LIFT")){ if(n%6==0) TOP=1; else if(n%2==0||n%3==0||isprime) EMIT=0; }
    int EMITSAVE=EMIT;
    if(EMIT){ sprintf(fn,"%s/N%04d.lean",argv[3],n); TF=fopen(fn,"w");
      fprintf(TF,"import Erdos883.CnTop\n\n/-! Certificate for cnCheck at n = %d (generated by scripts/cn_gen.c). -/\n\nnamespace Erdos883.Cn.N%04d\n\n",n,n);
      #define PL(name,arr,len) { fprintf(TF,"def " name " : List ℕ := ["); for(int i=0;i<len;i++) fprintf(TF,"%s%d",i?",":"",arr[i]); fprintf(TF,"]\n"); }
      PL("uL",U,N) PL("tL",T,NT)
      #define PB(name,arr,len) { fprintf(TF,"def " name " : ℕ := 0x"); if(len==0) fprintf(TF,"0"); for(int i=len-1;i>=0;i--){ if(arr[i]>65535){fprintf(stderr,"overflow\n");exit(1);} fprintf(TF,"%04x",arr[i]); } fprintf(TF,"\n"); }
      PB("ev",HEv,N) PB("tt",HT,N) PB("eu",HEu,N) PB("nu",NCU,N) PB("et",HE,NT)
      if(getenv("UB")){
        fprintf(TF,"def fu : List (List ℕ) := [");
        for(int i=0;i<N;i++){ int y=U[i],c=0; fprintf(TF,"%s[",i?",":""); for(int p=5;p<=y;p++) if(y%p==0){ while(y%p==0) y/=p; fprintf(TF,"%s%d",c++?",":"",p);} fprintf(TF,"]"); }
        fprintf(TF,"]\ndef ft : List (List ℕ) := [");
        for(int i=0;i<NT;i++){ int y=T[i]/3,c=0; while(y%3==0) y/=3; fprintf(TF,"%s[",i?",":""); for(int p=5;p<=y;p++) if(y%p==0){ while(y%p==0) y/=p; fprintf(TF,"%s%d",c++?",":"",p);} fprintf(TF,"]"); }
        fprintf(TF,"]\ndef F : Fac := ⟨fu, ft⟩\n");
      }
    }
    if(getenv("LIFT") && !EMIT) continue;
    for(int m=1;m<=Mq;m++){ if(TOP && m<Mq) continue; EMIT = EMITSAVE && (!TOP || m==Mq); EM("def T%d : List ℕ := [",m); cover(0,N-1,0,NT,m); if(EMIT){ fseek(TF,-1,SEEK_CUR); } EM("]\n"); }
    EMIT=EMITSAVE;
    if(EMIT){
      fprintf(TF,"\ndef trees : List (List ℕ) := [");
      for(int m=1;m<=Mq;m++){ if(TOP && m<Mq) fprintf(TF,"%s[]",m>1?", ":""); else fprintf(TF,"%sT%d",m>1?", ":"",m); }
      fprintf(TF,"]\n\ndef C : Cert := ⟨uL, tL, ev, tt, eu, nu, et, trees⟩\n\n");
      fprintf(TF,"theorem hv : validB %d C.uL C.tL = true := by decide +kernel\n",n);
      fprintf(TF,"theorem h1 : checkSufB (cntNC (lEv %d)) (tget C.ev) C.uL 0 = true := by decide +kernel\n",n);
      fprintf(TF,"theorem h2 : checkSufB (cntNC (lT %d)) (tget C.tt) C.uL 0 = true := by decide +kernel\n",n);
      fprintf(TF,"theorem h3 : checkSufB (cntNC (lE %d)) (tget C.eu) C.uL 0 = true := by decide +kernel\n",n);
      fprintf(TF,"theorem h4 : checkSufB (ncL %d) (tget C.nu) C.uL 0 = true := by decide +kernel\n",n);
      fprintf(TF,"theorem h5 : checkSufB (cntNC (lE %d)) (tget C.et) C.tL 0 = true := by decide +kernel\n\n",n);
      if(TOP){ fprintf(TF,"theorem mtop : chkM %d C %d = true := by decide +kernel\n\n/-- The statement at `n = %d` for the new top `m = %d`. -/\ntheorem top : ∀ A : Finset ℕ, A ⊆ Finset.Icc 1 %d → f %d < A.card → HasCycle A (2 * %d + 1) :=\n  statement_one_m hv h1 h2 h3 h4 h5 mtop\n\nend Erdos883.Cn.N%04d\n",n,Mq,n,Mq,n,n,Mq,n); fclose(TF); goto done; }
      for(int m=1;m<=Mq;m++) fprintf(TF,"theorem m%d : chkM %d C %d = true := by decide +kernel\n",m,n,m);
      fprintf(TF,"\n/-- The main statement at `n = %d`. -/\ntheorem statement : ∀ A : Finset ℕ, A ⊆ Finset.Icc 1 %d → f %d < A.card →\n    ∀ m, 1 ≤ m → m ≤ %d / 6 → HasCycle A (2 * m + 1) :=\n  statement_of_parts2 hv h1 h2 h3 h4 h5 (by\n    intro m h1 h2\n    have h3 : m ≤ %d := by omega\n    interval_cases m\n",n,n,n,n,Mq);
      for(int m=1;m<=Mq;m++) fprintf(TF,"    · exact m%d\n",m);
      fprintf(TF,"    )\n\nend Erdos883.Cn.N%04d\n",n,n);
      fclose(TF); }
    done:
    printf("%d N=%d NT=%d q=%d %s fails=%ld leaves=%ld wleaves=%ld evals=%ld\n",n,N,NT,Mq,fails?"FAIL":"PASS",fails,leaves,wleaves,evals); fflush(stdout);
  }
}
