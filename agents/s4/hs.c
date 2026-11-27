// S4 independent hitting-set search. Own derivation; see REPORT.md.
// usage: hs n [mlo mhi]    env: BUD (budget, default N-1), CAP (step cap for restricted passes; 0 => none, plain first-found),
//        SYM=0 (each vertex its own class), WMASK (decimal universe mask), UNITFIRST=1 (branch unit classes first)
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
typedef uint64_t u64;
static int n, L, K;            // K = number of classes
static u64 adj[64], cmask[64]; // class vertex masks
static int cls[64], isunit[64];
static u64 alive, frozenV;     // frozenV: vertex mask of frozen classes
static long CAP=100; static int UF=0;
static u64 nodes;
static int path[64], cyc[64];
static long steps; static long lim; static int Jcur; static u64 clsbitv[64];
static int gcd(int a,int b){while(b){int t=a%b;a=b;b=t;}return a;}
static int rad(int x){int r=1;for(int p=2;p<=x;p++)if(x%p==0){r*=p;while(x%p==0)x/=p;}return r;}
static u64 NFbit[64]; // per-vertex class bit if non-frozen else 0 (recomputed per call)
static int dfs(int s,int v,int len,u64 allowed,u64 used){
  if(++steps>lim) return 0;
  if(len==L-1){ // need closing vertex w adjacent to v and s
    u64 c=adj[v]&allowed&adj[s];
    while(c){int w=__builtin_ctzll(c); c&=c-1;
      u64 nu=used|NFbit[w]; if(__builtin_popcountll(nu)>Jcur) continue;
      path[len]=w; return 1;}
    return 0;}
  u64 c=adj[v]&allowed;
  while(c){int w=__builtin_ctzll(c); c&=c-1; u64 nu=used|NFbit[w];
    if(__builtin_popcountll(nu)>Jcur) continue;
    path[len]=w;
    if(dfs(s,w,len+1,allowed&~(1ULL<<w),nu)) return 1;}
  return 0;
}
static int BIP=0;
static int bipartite(void){ int col[64]; for(int i=0;i<64;i++)col[i]=-1; u64 rem=alive;
  while(rem){int s=__builtin_ctzll(rem); int st[64],sp=0; st[sp++]=s; col[s]=0;
    while(sp){int v=st[--sp]; u64 c=adj[v]&alive; while(c){int w=__builtin_ctzll(c);c&=c-1; if(col[w]<0){col[w]=1-col[v];st[sp++]=w;} else if(col[w]==col[v]) return 0;}}
    for(int i=0;i<n;i++) if(col[i]>=0) rem&=~(1ULL<<i);}
  return 1;}
static int findcycle(int Jstart){
  if(BIP && bipartite()) return -1; // returns Jfound or -1
  for(int v=0;v<n;v++) NFbit[v]=((frozenV>>v)&1)?0:(1ULL<<cls[v]);
  if(CAP==0) Jstart=L;
  for(Jcur=Jstart;Jcur<=L;Jcur++){
    steps=0; lim=(Jcur==L||CAP==0)?(1L<<60):CAP;
    u64 rem=alive;
    while(rem){int s=__builtin_ctzll(rem); rem&=rem-1;
      u64 allowed=alive&~((2ULL<<s)-1);
      u64 used=NFbit[s]; if(__builtin_popcountll(used)>Jcur) continue;
      path[0]=s;
      u64 c=adj[s]&allowed;
      while(c){int w=__builtin_ctzll(c); c&=c-1; u64 nu=used|NFbit[w]; if(__builtin_popcountll(nu)>Jcur) continue;
        path[1]=w;
        if(L==2){} 
        if(L==3){ u64 x=adj[w]&allowed&adj[s]&~(1ULL<<w); (void)x; }
        if(dfs(s,w,2,allowed&~(1ULL<<w),nu)) return Jcur;
      }
    }
    if(CAP==0) break; // unlimited pass already exhaustive
  }
  return -1;
}
static int solve(int bud,int Jhint){
  nodes++;
  int J=findcycle(Jhint); if(J<0) return 1;
  if(bud==0) return 0;
  int cl[64],nc=0; u64 seen=0;
  for(int i=0;i<L;i++){int v=path[i]; if((frozenV>>v)&1) continue; int c=cls[v]; if(!((seen>>c)&1)){seen|=1ULL<<c; cl[nc++]=c;}}
  if(nc==0) return 0;
  if(UF){ // unit classes first (stable)
    int t[64],k=0; for(int i=0;i<nc;i++) if(isunit[cl[i]]) t[k++]=cl[i]; for(int i=0;i<nc;i++) if(!isunit[cl[i]]) t[k++]=cl[i]; memcpy(cl,t,sizeof(int)*nc);}
  u64 sA=alive,sF=frozenV; int res=0;
  for(int i=0;i<nc&&!res;i++){
    int c=cl[i]; u64 av=alive&cmask[c]; int v=__builtin_ctzll(av);
    alive&=~(1ULL<<v);
    res=solve(bud-1,J>1?J-1:0);
    alive=sA;
    if(res) break;
    frozenV|=cmask[c];            // later branches may not delete more from this class
  }
  frozenV=sF; return res;
}
int main(int argc,char**argv){
  n=atoi(argv[1]); int N=0; for(int x=1;x<=n;x++) if(gcd(x,6)==1) N++;
  int mlo=argc>2?atoi(argv[2]):1, mhi=argc>3?atoi(argv[3]):n/6;
  if(getenv("CAP")) CAP=atol(getenv("CAP")); if(getenv("BIP")) BIP=atoi(getenv("BIP")); if(getenv("UNITFIRST")) UF=atoi(getenv("UNITFIRST"));
  int sym=1; if(getenv("SYM")) sym=atoi(getenv("SYM"));
  u64 W=(n==64)?~0ULL:((1ULL<<n)-1); if(getenv("WMASK")) W&=strtoull(getenv("WMASK"),0,10);
  for(int a=1;a<=n;a++){adj[a-1]=0; for(int b=1;b<=n;b++) if(a!=b&&gcd(a,b)==1) adj[a-1]|=1ULL<<(b-1);}
  int rr[64]; K=0;
  for(int x=1;x<=n;x++){ int r=sym?rad(x):x,k; for(k=0;k<K;k++)if(rr[k]==r)break; if(k==K){rr[K]=r;cmask[K]=0;isunit[K]=(gcd(x,6)==1);K++;} cls[x-1]=k; cmask[k]|=1ULL<<(x-1);}
  for(int k=0;k<K;k++) cmask[k]&=W;
  int bud=N-1; if(getenv("BUD")) bud=atoi(getenv("BUD"));
  for(int m=mlo;m<=mhi;m++){
    L=2*m+1; alive=W; frozenV=0; nodes=0;
    int r=solve(bud,0);
    printf("n=%d N=%d bud=%d m=%d: %s nodes=%llu\n",n,N,bud,m,r?"KILLABLE":"none",(unsigned long long)nodes); fflush(stdout);
  }
}
