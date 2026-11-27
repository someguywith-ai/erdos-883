// Q1: brute-force check of the mode-P pool lower bounds used by C(n).
//  evens<=n coprime to ab      >= ceil(n/2 rho(a)rho(b) - 2^(W2-1))
//  T<=n coprime to ab          >= ceil(n/6 rho(a)rho(b) - 2^(W2-1))
//  E<=n coprime to tau tau'/tau u >= ceil(n/3 rho rho' - (2/3)2^W2)
//  T<=n coprime to u           >= ceil(n/6 rho(u) - 2^(W-1))
//  units<=n coprime to u       >= ceil(n/3 rho(u) - 2^W)
// Enumerates all disjoint pairs (P1,P2) of squarefree products of primes>=5, each <= n, with omega(P1)+omega(P2) >= W2-2
// (the main term with rho(P1)rho(P2)=rho(P1P2) is the worst case; shared primes only increase slack), and all single P<=n.
// Reports min over cases of (count - main)/2^omega and the min slack vs the stated bound.
#include <stdio.h>
#include <stdlib.h>
#include <math.h>
typedef long long ll;
static int pr[20000], np;
static ll cls(int c, ll M){ // # y<=M in class: 0 evens,1 T(3 mod 6),2 E(2,4 mod 6),3 U(1,5 mod 6)
  if(M<=0) return 0; if(c==0) return M/2; if(c==1) return (M+3)/6; if(c==2) return M/2-M/6; return (M+5)/6+(M+1)/6; }
static ll cnt(int c, ll n, int *P, int w){ ll s=0; for(int m=0;m<(1<<w);m++){ ll d=1; int b=0; for(int i=0;i<w;i++) if(m>>i&1){ d*=P[i]; b++; if(d>n){d=n+1;} } s += (b&1? -1:1)*cls(c, d>n?0:n/d); } return s; }
static int W2of(ll x){ int best=0; for(int K=1;K<=20;K++){ int ok=0; for(int m=0;m<(1<<K)&&!ok;m++){ double a=1,b=1; for(int i=0;i<K;i++){ if(m>>i&1) a*=pr[i]; else b*=pr[i]; } if(a<=x&&b<=x) ok=1; } if(ok) best=K; else break; } return best; }
static int Wof(ll x){ ll p=1; int w=0; while(p*pr[w]<=x){ p*=pr[w]; w++; } return w; }
// enumerate squarefree P<=n of primes>=5
static int sets[400000][9], sw[400000]; static ll sval[400000]; static int ns;
static void rec(int i, ll prod, int *cur, int w, ll n){ if(w>0){ for(int k=0;k<w;k++) sets[ns][k]=cur[k]; sw[ns]=w; sval[ns]=prod; ns++; }
  for(int j=i;j<np;j++){ if(prod*pr[j]>n) break; cur[w]=pr[j]; rec(j+1,prod*pr[j],cur,w+1,n); } }
int main(int argc,char**argv){
  for(int x=5;np<14000;x++){ int ok=1; for(int d=2;d*d<=x;d++) if(x%d==0){ok=0;break;} if(ok) pr[np++]=x; }
  for(int ai=1;ai<argc;ai++){ ll n=atoll(argv[ai]); int W=Wof(n), W2=W2of(n); ns=0; int cur[10];
    // only primes up to n matter; restrict list for enumeration (all primes>=5 up to n would be too many for w>=1 singles at big n,
    // but singles with w=1 have error <=1 so we include primes up to min(n,5000) for singles and all for multi-prime sets via product bound)
    int saved=np; while(np>0 && pr[np-1]>n) np--; rec(0,1,cur,0,n); np=saved;
    double minEv=1e18,minT=1e18,minE=1e18,minX=1e18,minY=1e18; long pairs=0;
    for(int i=0;i<ns;i++){ // singles: X and Y bounds
      double rho=1; for(int k=0;k<sw[i];k++) rho*=1.0-1.0/sets[i][k];
      ll ct=cnt(1,n,sets[i],sw[i]); double s=ct-(ceil(n/6.0*rho-pow(2,W-1)-1e-7)); if(s<minX) minX=s;
      int P[12]; for(int k=0;k<sw[i];k++) P[k]=sets[i][k];
      ll cu=cnt(3,n,P,sw[i]); s=cu-ceil(n/3.0*rho-pow(2,W)-1e-7); if(s<minY) minY=s; }
    int thr = n>20000? W2-1 : W2-2; static int byw[10][400000]; int nb[10]={0};
    for(int i=0;i<ns;i++) byw[sw[i]][nb[sw[i]]++]=i;
    for(int wa=1;wa<10;wa++) for(int wb=wa;wb<10;wb++){ if(wa+wb<thr) continue;
    for(int ii=0;ii<nb[wa];ii++) for(int jj=(wa==wb?ii:0);jj<nb[wb];jj++){ int i=byw[wa][ii], j=byw[wb][jj];
        int P[20],w=0,dis=1; for(int k=0;k<sw[i];k++) P[w++]=sets[i][k]; for(int k=0;k<sw[j];k++){ for(int l=0;l<sw[i];l++) if(sets[i][l]==sets[j][k]) dis=0; P[w++]=sets[j][k]; }
        if(!dis) continue; if(w>W2){ printf("omega>W2 ?! n=%lld\n",n); }
        double rho=1; for(int k=0;k<w;k++) rho*=1.0-1.0/P[k]; pairs++;
        double s;
        s=cnt(0,n,P,w)-ceil(n/2.0*rho-pow(2,W2-1)-1e-7); if(s<minEv) minEv=s;
        s=cnt(1,n,P,w)-ceil(n/6.0*rho-pow(2,W2-1)-1e-7); if(s<minT) minT=s;
        s=cnt(2,n,P,w)-ceil(n/3.0*rho-pow(2,W2)*2.0/3-1e-7); if(s<minE) minE=s; } }
    printf("n=%lld W=%d W2=%d sets=%d pairs=%ld  min slack: Ev %.0f  Tu %.0f  E(TT/TU) %.0f  X(T vs u) %.0f  Y(U vs u) %.0f\n",n,W,W2,ns,pairs,minEv,minT,minE,minX,minY); fflush(stdout);
  }
  return 0; }
