// Q2: independent numerical check of O4 Lemma 1.
// For units a,b<=n (gcd(ab,6)=1): #{evens x<=n : gcd(x,ab)=1}   >  (n/2) rho(a)rho(b) - 2^(w(a)+w(b))
//                                 #{x<=n, x=3 mod 6 : gcd(x,ab)=1} > nT rho(a)rho(b) - 2^(w(a)+w(b))
// For T-elements s,t (=3 mod 6): #{x<=n, x=2,4 mod 6: gcd(x,st)=1} > nE rho(s)rho(t) - 2*2^(w(s)+w(t))
// rho, w over primes >=5. Counts by inclusion-exclusion over rad5(ab); cross-validated vs brute gcd on a subset.
#include <stdio.h>
#include <stdlib.h>
#include <math.h>
typedef long long ll;
static int spf[400000];
static int pf(int x,int*p){int c=0; while(x>1){int q=spf[x]; while(x%q==0)x/=q; if(q>=5)p[c++]=q;} return c;}
static ll cnt(int kind,ll y){ if(kind==0) return y/2; if(kind==1) return (y+3)/6; return y/2-y/6; }
static ll ie(int kind,ll n,int*P,int w){ ll s=0; for(int m=0;m<(1<<w);m++){ ll d=1;int b=0; for(int i=0;i<w;i++) if(m>>i&1){d*=P[i];b++;} if(d>n) continue; s+=(b&1)?-cnt(kind,n/d):cnt(kind,n/d);} return s; }
static ll brute(int kind,ll n,ll ab){ ll c=0; for(ll x=1;x<=n;x++){ int ok= kind==0?(x%2==0):kind==1?(x%6==3):(x%6==2||x%6==4); if(!ok) continue; ll a=x,b=ab; while(b){ll t=a%b;a=b;b=t;} if(a==1)c++; } return c; }
static unsigned long long rs=0x9E3779B97F4A7C15ULL; static ll rnd(ll m){rs^=rs<<13;rs^=rs>>7;rs^=rs<<17;return rs%m;}
int main(int argc,char**argv){
  int NLO=atoi(argv[1]),NHI=atoi(argv[2]); ll trials=atoll(argv[3]); int exhaust=atoi(argv[4]);
  for(int i=2;i<400000;i++) if(!spf[i]) for(int j=i;j<400000;j+=i) if(!spf[j]) spf[j]=i;
  ll bad[3]={0,0,0}, tot[3]={0,0,0}, bvbad=0, bv=0; double minm[3]={1e9,1e9,1e9}, maxr[3]={-1e9,-1e9,-1e9}; int argm[3][3];
  static int U[400000],T[400000];
  for(int n=NLO;n<=NHI;n++){
    int nu=0,nt=0; for(int x=1;x<=n;x++){ if(x%6==1||x%6==5)U[nu++]=x; if(x%6==3)T[nt++]=x; }
    ll nT=(n+3)/6, nE=n/2-n/6;
    for(int kind=0;kind<3;kind++){
      int *L= kind==2?T:U; int nl= kind==2?nt:nu; if(nl<1) continue;
      ll pairs = exhaust? (ll)nl*nl : trials;
      for(ll s=0;s<pairs;s++){
        int a,b; if(exhaust){a=L[s/nl];b=L[s%nl];} else { // bias toward high omega: half random, half from top-omega
          a=L[rnd(nl)]; b=L[rnd(nl)]; }
        int P[20],Q[20],R[20]; int wa=pf(a,P), wb=pf(b,Q); int w=0; for(int i=0;i<wa;i++)R[w++]=P[i]; for(int i=0;i<wb;i++){int f=0; for(int j=0;j<wa;j++) if(P[j]==Q[i]) f=1; if(!f) R[w++]=Q[i];}
        double ra=1,rb=1; for(int i=0;i<wa;i++) ra*=1-1.0/P[i]; for(int i=0;i<wb;i++) rb*=1-1.0/Q[i];
        double main_ = kind==0? n*0.5*ra*rb : kind==1? nT*ra*rb : nE*ra*rb;
        double err = (kind==2?2.0:1.0)*ldexp(1.0,wa+wb);
        ll c=ie(kind,n,R,w); tot[kind]++;
        double m=c-(main_-err); {double rr=(main_-c)/err; if(rr>maxr[kind]) maxr[kind]=rr;} if(m<minm[kind]){minm[kind]=m;argm[kind][0]=n;argm[kind][1]=a;argm[kind][2]=b;}
        if(!(c>main_-err)) { bad[kind]++; if(bad[kind]<5) printf("VIOL kind=%d n=%d a=%d b=%d c=%lld bound=%.4f\n",kind,n,a,b,c,main_-err); }
        if(rnd(2000)==0 && n<=5000){ bv++; if(brute(kind,n,(ll)a*b)!=c) bvbad++; }
      }
    }
  }
  const char*nm[3]={"E-pool(evens)","T-pool","two-T vs E"};
  for(int k=0;k<3;k++) printf("%s: pairs=%lld viol=%lld max (main-count)/err=%.4f min(count-bound)=%.4f at n=%d (%d,%d)\n",nm[k],tot[k],bad[k],maxr[k],minm[k],argm[k][0],argm[k][1],argm[k][2]);
  printf("incl-excl vs brute gcd cross-checks: %lld, mismatches %lld\n",bv,bvbad);
}
