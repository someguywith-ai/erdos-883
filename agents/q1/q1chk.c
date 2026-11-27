// Q1: independent re-implementation of the finite-n criterion C(n) (pointwise, no boxes).
// Written from the strategy description (TU / UU / UU0 shapes, top-j bridges, forced tau_def / u'),
// not from crit.c. Exact rho ordering by integer cross-multiplication; exact pool counts by direct gcd loops (mode E).
// usage:
//   q1chk E nlo nhi                 : pointwise all (D,r,m), all admissible (shape,j), mode E. prints fails.
//   q1chk Ebox n < BOXD-lines       : for every point of every BOXD box (crit verbose E output), evaluate the claimed option (mode E)
//   q1chk Pbox n S seed < BOXD      : same in mode P (spec error terms), S sampled points per box (+corners)
//   q1chk Ppt n S seed              : S random points + corner points, search all options in mode P
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <math.h>
typedef long long ll;
static int n,N,NT,NE,NS,Q,W,W2;
static int *U,*T; // 1-based rank -> value
static int *spf;
static ll *rad5,*phi5;
static long double *rv; // rho value by x
static int MODE; // 0 = E exact, 1 = P product
static int gcd(int a,int b){while(b){int t=a%b;a=b;b=t;}return a;}
static int cmpx(const void*A,const void*B){ int x=*(const int*)A,y=*(const int*)B;
  __int128 l=(__int128)phi5[x]*rad5[y], r=(__int128)phi5[y]*rad5[x]; if(l<r) return -1; if(l>r) return 1; return x<y?-1:(x>y);}
static int firstprimes[40];
static void initprimes(void){int c=0; for(int x=5;c<40;x++){int ok=1; for(int d=2;d*d<=x;d++) if(x%d==0){ok=0;break;} if(ok) firstprimes[c++]=x;}}
static int Wof(ll x){ ll p=1; int w=0; while(p*firstprimes[w]<=x){p*=firstprimes[w]; w++;} return w; }
static int W2of(ll x){ // max K s.t. first K primes>=5 split into two groups each with product <= x (optimal union is an initial segment)
  int best=0; for(int K=1;K<=24;K++){ int ok=0; for(int msk=0;msk<(1<<K)&&!ok;msk++){ long double p1=1,p2=1; for(int i=0;i<K;i++){ if(msk>>i&1) p1*=firstprimes[i]; else p2*=firstprimes[i]; } if(p1<=x&&p2<=x) ok=1; } if(ok) best=K; else break; } return best; }
// ---- mode E tables
static int *cEv,*cTu,*cETT,*cETU,*Xt,*Yu; static int WU,WT;
#define I2(a,b,w) ((size_t)(a)*(w)+(b))
static const int INF=1<<29;
static void sufmin(int *t,int ra,int rb,int w){ for(int a=ra;a>=1;a--) for(int b=rb;b>=1;b--){ int v=t[I2(a,b,w)]; int x=t[I2(a+1,b,w)]; if(x<v)v=x; x=t[I2(a,b+1,w)]; if(x<v)v=x; t[I2(a,b,w)]=v; } }
static void buildE(void){
  WU=N+2; WT=NT+2;
  cEv=malloc(sizeof(int)*WU*WU); cTu=malloc(sizeof(int)*WU*WU); cETT=malloc(sizeof(int)*WT*WT); cETU=malloc(sizeof(int)*WT*WU);
  for(size_t i=0;i<(size_t)WU*WU;i++){cEv[i]=INF;cTu[i]=INF;} for(size_t i=0;i<(size_t)WT*WT;i++) cETT[i]=INF; for(size_t i=0;i<(size_t)WT*WU;i++) cETU[i]=INF;
  for(int a=1;a<=N;a++) for(int b=1;b<=N;b++) if(a!=b){ int ua=U[a],ub=U[b],ce=0,ct=0;
      for(int x=2;x<=n;x+=2) if(gcd(x,ua)==1&&gcd(x,ub)==1) ce++;
      for(int x=3;x<=n;x+=6) if(gcd(x,ua)==1&&gcd(x,ub)==1) ct++;
      cEv[I2(a,b,WU)]=ce; cTu[I2(a,b,WU)]=ct; }
  for(int a=1;a<=NT;a++) for(int b=1;b<=NT;b++) if(a!=b){ int c=0; for(int x=2;x<=n;x+=2) if(x%3 && gcd(x,T[a])==1&&gcd(x,T[b])==1) c++; cETT[I2(a,b,WT)]=c; }
  for(int a=1;a<=NT;a++) for(int b=1;b<=N;b++){ int c=0; for(int x=2;x<=n;x+=2) if(x%3 && gcd(x,T[a])==1&&gcd(x,U[b])==1) c++; cETU[I2(a,b,WU)]=c; }
  sufmin(cEv,N,N,WU); sufmin(cTu,N,N,WU); sufmin(cETT,NT,NT,WT); sufmin(cETU,NT,N,WU);
  // X[k][r]: min over u* of rank R>=k of the (r+1)-th highest T-rank coprime to u* (0 if fewer)
  Xt=malloc(sizeof(int)*(N+2)*(NT+2)); for(int k=0;k<=N+1;k++) for(int r=0;r<=NT+1;r++) Xt[I2(k,r,NT+2)]=INF;
  for(int R=1;R<=N;R++){ int c=0; int *lst=malloc(sizeof(int)*(NT+1)); for(int a=NT;a>=1;a--) if(gcd(U[R],T[a])==1) lst[c++]=a;
    for(int r=0;r<=NT;r++){ int v=r<c?lst[r]:0; for(int k=1;k<=R;k++) if(v<Xt[I2(k,r,NT+2)]) Xt[I2(k,r,NT+2)]=v; } free(lst);}
  // Y[k]: min over R>=k of: smallest coprime rank c<R with c + NC(c+1,R-1) >= k-1 ; 0 if NC(1,R-1)>=k-1 (u' may not exist)
  Yu=malloc(sizeof(int)*(N+2)); for(int k=0;k<=N+1;k++) Yu[k]=INF;
  int *NCs=malloc(sizeof(int)*(N+2));
  for(int R=1;R<=N;R++){ // NCs[c] = #noncoprime in [c, R-1]
    NCs[R]=0; for(int c=R-1;c>=1;c--) NCs[c]=NCs[c+1]+(gcd(U[c],U[R])>1);
    for(int k=1;k<=R;k++){ int v;
      if(NCs[1]>=k-1) v=0; else { v=0; for(int c=1;c<R;c++) if(gcd(U[c],U[R])==1 && c+NCs[c+1]>=k-1){ v=c; break; } }
      if(v<Yu[k]) Yu[k]=v; } }
  free(NCs);
}
// ---- mode P spec bounds
static inline ll cl(long double x){ return (ll)ceill(x-1e-7L); }
static inline long double ru(int a){ return rv[U[a]]; }
static inline long double rt(int a){ return rv[T[a]]; }
static ll LEv(int a,int b){ if(!MODE) return cEv[I2(a,b,WU)]; return cl((long double)n/2*ru(a)*ru(b)-ldexpl(1,W2-1)); }
static ll LTu(int a,int b){ if(!MODE) return cTu[I2(a,b,WU)]; return cl((long double)n/6*ru(a)*ru(b)-ldexpl(1,W2-1)); }
static ll LETT(int a,int b){ if(!MODE) return cETT[I2(a,b,WT)]; return cl((long double)n/3*rt(a)*rt(b)-ldexpl(1,W2)*2/3); }
static ll LETU(int a,int b){ if(!MODE) return cETU[I2(a,b,WU)]; return cl((long double)n/3*rt(a)*ru(b)-ldexpl(1,W2)*2/3); }
static int Xof(int k,int r){ if(!MODE) return Xt[I2(k,r,NT+2)]; ll L=cl((long double)n/6*ru(k)-ldexpl(1,W-1)); ll x=L-r; if(x<1) return 0; if(x>NT) x=NT; return (int)x; }
static int Yof(int k){ if(!MODE) return Yu[k]; ll L=cl((long double)n/3*ru(k)-ldexpl(1,W)); ll nc=N-L; if(nc<0) nc=0; ll y=k-1-nc; return y<1?0:(int)y; }
// ---- lists
static int *sq,*tmp; static ll *lam; static int *cnt;
static void ilv(int *x,int L,int *o){ int lo=0,hi=L-1; for(int p=0;p<L;p++) o[p]=(p&1)? x[lo++] : x[hi--]; } // x ascending -> top,bottom,2nd top,...
static int hallok(int m){ // sorted lam_(i)>=i
  for(int i=0;i<=m;i++) cnt[i]=0;
  for(int i=0;i<m;i++){ ll v=lam[i]; if(v<1) return 0; if(v>m) v=m; cnt[v]++; }
  int c=0; for(int v=1;v<=m;v++){ c+=cnt[v]; if(c>v) return 0; } return 1; }
static inline ll pos(ll x){return x<0?0:x;}
// evaluate option at a point. shape 0 TU, 1 UU, 2 UU0 (t=0)
static int evalopt(int shape,int j,int t,int D,int r,int m){
  int k=D+r+1, DE=D<NE?D:NE; int L=0;
  if(k>N||r>NT||m>Q||j+t!=m+1) return 0;
  if(shape==0){ if(j<1||j>k||t<1||t>NT-r) return 0; int X=Xof(k,r); if(X<1) return 0;
    for(int i=0;i<j;i++) tmp[i]=k-j+1+i; int *b=sq; ilv(tmp,j,b);
    int *c=sq+j; c[0]=X; for(int i=0;i<t-1;i++) tmp[i]=NT-r-t+1+i; ilv(tmp,t-1,c+1);
    for(int p=0;p+1<j;p++) lam[L++]=pos(LEv(b[p],b[p+1])-D)+pos(LTu(b[p],b[p+1])-r-t);
    for(int p=0;p+1<t;p++) lam[L++]=LETT(c[p],c[p+1])-DE;
    lam[L++]=LETU(c[t-1],b[j-1])-DE;
  } else if(shape==1){ if(j<2||j>k||t<1||t>NT-r) return 0; int Y=Yof(k); if(Y<1) return 0;
    for(int i=0;i<j-2;i++) tmp[i]=k-j+1+i; tmp[j-2]=k; int *b=sq; ilv(tmp,j-1,b);
    int *c=sq+j; for(int i=0;i<t;i++) tmp[i]=NT-r-t+1+i; ilv(tmp,t,c);
    for(int p=0;p+1<j-1;p++) lam[L++]=pos(LEv(b[p],b[p+1])-D)+pos(LTu(b[p],b[p+1])-r-t);
    lam[L++]=LETU(c[0],Y)-DE;
    for(int p=0;p+1<t;p++) lam[L++]=LETT(c[p],c[p+1])-DE;
    lam[L++]=LETU(c[t-1],b[j-2])-DE;
  } else { if(t!=0||j<2||j>k) return 0; int Y=Yof(k); if(Y<1) return 0;
    for(int i=0;i<j-2;i++) tmp[i]=k-j+1+i; tmp[j-2]=k; int *b=sq; ilv(tmp,j-1,b); b[j-1]=Y;
    for(int p=0;p+1<j;p++) lam[L++]=pos(LEv(b[p],b[p+1])-D)+pos(LTu(b[p],b[p+1])-r);
  }
  if(L!=m){ fprintf(stderr,"length bug %d %d\n",L,m); exit(1);} return hallok(m);
}
static int anyopt(int D,int r,int m,int *sh,int *jj){
  int k=D+r+1;
  if(m+1<=k && evalopt(2,m+1,0,D,r,m)){*sh=2;*jj=m+1;return 1;}
  for(int j=1;j<=m&&j<=k;j++){ int t=m+1-j; if(evalopt(0,j,t,D,r,m)){*sh=0;*jj=j;return 1;} if(j>=2&&evalopt(1,j,t,D,r,m)){*sh=1;*jj=j;return 1;} }
  return 0; }
static void setup(int nn){
  n=nn; N=0;NT=0;NE=0; NS=n/6; Q=n/6;
  free(U);free(T); U=malloc(sizeof(int)*(n+2)); T=malloc(sizeof(int)*(n+2));
  for(int x=1;x<=n;x++){ int r=x%6; if(r==1||r==5) U[++N]=x; else if(r==3) T[++NT]=x; else if(r==2||r==4) NE++; }
  qsort(U+1,N,sizeof(int),cmpx); qsort(T+1,NT,sizeof(int),cmpx);
  W=Wof(n); W2=W2of(n);
  free(sq);free(tmp);free(lam);free(cnt); sq=malloc(sizeof(int)*(2*n+10)); tmp=malloc(sizeof(int)*(n+10)); lam=malloc(sizeof(ll)*(n+10)); cnt=malloc(sizeof(int)*(n+10));
}
static void initx(int M){ spf=calloc(M+1,sizeof(int)); for(int i=2;i<=M;i++) if(!spf[i]) for(int j=i;j<=M;j+=i) if(!spf[j]) spf[j]=i;
  rad5=malloc(sizeof(ll)*(M+1)); phi5=malloc(sizeof(ll)*(M+1)); rv=malloc(sizeof(long double)*(M+1));
  for(int x=1;x<=M;x++){ int y=x; ll r=1,f=1; long double v=1; while(y>1){int p=spf[y]; while(y%p==0) y/=p; if(p>=5){ r*=p; f*=(p-1); v*=(1.0L-1.0L/p);} } rad5[x]=r; phi5[x]=f; rv[x]=v; } }
static ll rnd_state=88172645463325252LL; static ll rnd(void){ rnd_state^=rnd_state<<13; rnd_state^=rnd_state>>7; rnd_state^=rnd_state<<17; return rnd_state&0x7fffffffffffLL; }
static int claimed(int fam,int shape,int jm,int tm,int rlo,int D,int r,int m,int *J,int *Tt){
  if(shape==2){ *J=m+1; *Tt=0; return 1; }
  if(fam==0){ *J=jm; *Tt=m+1-jm; } else if(fam==1){ *Tt=tm; *J=m+1-tm; } else { *J=jm+(r-rlo); *Tt=tm-(r-rlo); }
  return 1; }
int main(int argc,char**argv){
  initprimes();
  if(!strcmp(argv[1],"E")||!strcmp(argv[1],"Pall")){ MODE=(argv[1][0]=='P'); int lo=atoi(argv[2]),hi=atoi(argv[3]); initx(hi+5);
    for(int nn=lo;nn<=hi;nn++){ setup(nn); if(!MODE) buildE(); long pts=0,fails=0;
      for(int D=0;D<=N-1;D++) for(int r=0;r<=NT&&D+r+1<=N;r++) for(int m=1;m<=Q;m++){ int sh,jj; pts++; if(!anyopt(D,r,m,&sh,&jj)){ fails++; if(fails<=100000) printf("  FAIL n=%d D=%d r=%d m=%d k=%d\n",n,D,r,m,D+r+1);} }
      printf("%d N=%d NT=%d q=%d points=%ld fails=%ld\n",n,N,NT,Q,pts,fails); fflush(stdout);
      if(!MODE){free(cEv);free(cTu);free(cETT);free(cETU);free(Xt);free(Yu);} }
    return 0; }
  if(!strcmp(argv[1],"Ebox")||!strcmp(argv[1],"Pbox")){ MODE=(argv[1][0]=='P'); int nn=atoi(argv[2]); int S=argc>3?atoi(argv[3]):0; if(argc>4) rnd_state^=atoll(argv[4])*2654435761LL;
    initx(nn+5); setup(nn); if(!MODE) buildE();
    long famcnt[5]={0,0,0,0,0}; char line[512]; long boxes=0,pts=0,bad=0,badany=0;
    while(fgets(line,sizeof line,stdin)){ if(strncmp(line,"BOXD",4)) continue; int a[12]; if(sscanf(line+4,"%d %d %d %d %d %d %d %d %d %d %d %d",a,a+1,a+2,a+3,a+4,a+5,a+6,a+7,a+8,a+9,a+10,a+11)<10) continue;
      int Dlo=a[0],Dhi=a[1],rlo=a[2],rhi=a[3],mlo=a[4],mhi=a[5],sh=a[6],jm=a[7],tm=a[8],fam=a[9];
      { static double frac=-1; if(frac<0){ frac=getenv("BOXFRAC")?atof(getenv("BOXFRAC")):1.0; } if(frac<1.0 && (rnd()%1000000)>=frac*1000000) continue; }
      boxes++; famcnt[fam<3?fam:3]++; if(sh==2) famcnt[4]++;
      long vol=(long)(Dhi-Dlo+1)*(rhi-rlo+1)*(mhi-mlo+1);
      int full = (!MODE && S==0) || vol<=S;
      long iters = full? vol : S+8;
      for(long it=0;it<iters;it++){ int D,r,m;
        if(full){ long z=it; D=Dlo+z%(Dhi-Dlo+1); z/=(Dhi-Dlo+1); r=rlo+z%(rhi-rlo+1); z/=(rhi-rlo+1); m=mlo+z; }
        else if(it<8){ D=(it&1)?Dhi:Dlo; r=(it&2)?rhi:rlo; m=(it&4)?mhi:mlo; }
        else { D=Dlo+rnd()%(Dhi-Dlo+1); r=rlo+rnd()%(rhi-rlo+1); m=mlo+rnd()%(mhi-mlo+1); }
        if(D+r+1>N||r>NT||m>Q||m<1) continue; pts++;
        int J,Tt; claimed(fam,sh,jm,tm,rlo,D,r,m,&J,&Tt);
        if(!evalopt(sh,J,Tt,D,r,m)){ bad++; int s2,j2; int ok=anyopt(D,r,m,&s2,&j2); if(!ok) badany++;
          if(bad<=10) printf("  CLAIM-FAIL n=%d box[%d,%d]x[%d,%d]x[%d,%d] fam=%d shape=%d j=%d t=%d at D=%d r=%d m=%d ; other option %s\n",n,Dlo,Dhi,rlo,rhi,mlo,mhi,fam,sh,J,Tt,D,r,m,ok?"passes":"NONE"); } }
    }
    printf("%s n=%d boxes=%ld (famA=%ld famB=%ld famC=%ld UU0=%ld) points=%ld claimfail=%ld nooption=%ld\n",argv[1],n,boxes,famcnt[0],famcnt[1],famcnt[2],famcnt[4],pts,bad,badany); return 0; }
  if(!strcmp(argv[1],"Ppt")){ MODE=1; int nn=atoi(argv[2]); int S=atoi(argv[3]); if(argc>4) rnd_state^=atoll(argv[4])*2654435761LL; initx(nn+5); setup(nn);
    long pts=0,fails=0;
    for(int it=0;it<S;it++){ int D,r,m;
      int c=it%10;
      if(c<3){ D=rnd()%N; r=rnd()%(NT+1); m=1+rnd()%Q; }
      else if(c==3){ r=rnd()%(NT+1); D=N-1-r; m=1+rnd()%Q; }           // k=N
      else if(c==4){ D=rnd()%N; r=NT; m=Q-rnd()%3; }                   // all T deleted
      else if(c==5){ D=0; r=rnd()%(NT+1); m=Q; }
      else if(c==6){ r=rnd()%(NT+1); D=rnd()%N; m=Q; }
      else if(c==7){ int k=NT-3+rnd()%7; r=rnd()%(NT+1); D=k-1-r; m=Q-(int)(rnd()%5); }
      else if(c==8){ D=rnd()%5; r=rnd()%5; m=1+rnd()%Q; }
      else { r=NT-(int)(rnd()%5); D=N-1-r-(int)(rnd()%5); m=Q-(int)(rnd()%5); }
      if(D<0||r<0||r>NT||D+r+1>N||m<1||m>Q) continue; pts++; int sh,jj;
      if(!anyopt(D,r,m,&sh,&jj)){ fails++; if(fails<=10) printf("  PFAIL n=%d D=%d r=%d m=%d k=%d\n",n,D,r,m,D+r+1);} }
    printf("Ppt n=%d N=%d NT=%d q=%d W=%d W2=%d points=%ld fails=%ld\n",n,N,NT,Q,W,W2,pts,fails); return 0; }
  return 1; }
