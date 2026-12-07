// R3: for each n, m: is there D subset [n], |D|<=BUD (default N-1), such that G([n]\D) has no C_{2m+1}?
// Hitting-set branching on a found cycle, with twin-class (same radical) symmetry. Exhausted search => none (verified).
// usage: kill n [budget_offset=0] [nosym=0] [mlo mhi]
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
typedef uint64_t u64;
static int n,L,ncls; static u64 adj[64]; static int cls[64], mult[64], members[64][16];
static int gcd(int a,int b){while(b){int t=a%b;a=b;b=t;}return a;}
static int rad(int x){int r=1;for(int p=2;p<=x;p++)if(x%p==0){r*=p;while(x%p==0)x/=p;}return r;}
static long CAP=3000; static u64 nodes; static int nosym;
static int dd[64]; // deleted count per class
static u64 alive, frozen; // frozen: class mask (bit per class)
static u64 usedNF; static int J; static int path[64];
static int cyc[64]; static int PB=4; static int found; static int bestcls[64]; static int bestn;
static long steps, LIM;
static int dfs(int s,int v,int len,u64 allowed,u64 used){
  if(++steps>LIM) return 0;
  if(len==L){ if((adj[v]>>s)&1){ // record
      memcpy(cyc,path,sizeof(int)*L); bestn=0; for(int i=0;i<L;i++){int c=cls[path[i]]; if(!((frozen>>c)&1)){int k;for(k=0;k<bestn;k++)if(bestcls[k]==c)break; if(k==bestn)bestcls[bestn++]=c;}}
      return 1;} return 0;}
  u64 c=adj[v]&allowed;
  while(c){int w=__builtin_ctzll(c); c&=c-1; int cw=cls[w]; u64 nu=used;
    if(!((frozen>>cw)&1)) nu|=1ULL<<cw;
    if(__builtin_popcountll(nu)>J) continue;
    path[len]=w;
    if(dfs(s,w,len+1,allowed&~(1ULL<<w),nu)) return 1;}
  return 0;
}
static int HD=1; static int packmode=0; static int Jhint=0, foundJ;
static int findcycle(void){ // min-cost cycle, sets bestcls
  for(J=Jhint;J<=L;J++){
    steps=0; LIM=(J==L&&!packmode)?(1L<<60):CAP;
    u64 rem=alive;
    while(rem){int s=__builtin_ctzll(rem); rem&=rem-1;
      u64 allowed=alive&~((2ULL<<s)-1);
      u64 used=0; if(!((frozen>>cls[s])&1)) used=1ULL<<cls[s];
      if(__builtin_popcountll(used)>J) continue;
      path[0]=s;
      u64 c=adj[s]&allowed;
      while(c){int w=__builtin_ctzll(c); c&=c-1; u64 nu=used; if(!((frozen>>cls[w])&1)) nu|=1ULL<<cls[w];
        if(__builtin_popcountll(nu)>J) continue; path[1]=w;
        if(dfs(s,w,2,allowed&~(1ULL<<w),nu)){foundJ=J; return 1;}}
    }
  }
  return 0;
}
static u64 delmask[64]; 
static int solve(int bud){ // returns 1 if a killing set exists
  nodes++;
  int hin=Jhint; if(!findcycle()) return 1;           // no cycle in current graph: killed
  int myJ=foundJ;
  if(bud==0) return 0;
  int bn=bestn, bc[64]; memcpy(bc,bestcls,sizeof(int)*bn);
  if(bn==0) return 0;                  // cycle only through frozen classes
  u64 savedF=frozen, savedA=alive;
  if(bud<=PB){ // disjoint-cycle packing bound (disjoint on deletable vertices)
    int k=1, sJ=Jhint, sfJ=foundJ, sbn=bestn; int sbc[64]; memcpy(sbc,bestcls,sizeof sbc);
    int pc[64]; memcpy(pc,cyc,sizeof pc);
    int prune=0;
    while(1){
      for(int i=0;i<L;i++){int v=pc[i]; if(!((frozen>>cls[v])&1)) alive&=~(1ULL<<v);}
      if(bestn==0 && k>1){prune=1;break;}
      if(k>bud){prune=1;break;}
      Jhint=myJ; packmode=1; int fc=findcycle(); packmode=0; if(!fc) break;
      memcpy(pc,cyc,sizeof pc); k++;
      if(bestn==0){prune=1;break;}
    }
    alive=savedA; Jhint=sJ; foundJ=sfJ; bestn=sbn; memcpy(bestcls,sbc,sizeof sbc);
    if(prune){ return 0; }
  }
  int res=0;
  for(int i=0;i<bn&&!res;i++){
    int K=bc[i]; int v=members[K][dd[K]];
    dd[K]++; alive&=~(1ULL<<v);
    Jhint=myJ>HD?myJ-HD:0; res=solve(bud-1);
    dd[K]--; alive=savedA;
    if(res) break;
    if(!nosym) frozen|=1ULL<<K;
  }
  frozen=savedF; Jhint=hin;
  return res;
}
int main(int argc,char**argv){
  n=atoi(argv[1]); int boff=argc>2?atoi(argv[2]):0; nosym=argc>3?atoi(argv[3]):0;
  int N=0; for(int x=1;x<=n;x++) if(gcd(x,6)==1) N++;
  int q=n/6; int mlo=argc>4?atoi(argv[4]):1, mhi=argc>5?atoi(argv[5]):q;
  for(int a=1;a<=n;a++){adj[a-1]=0; for(int b=1;b<=n;b++) if(a!=b&&gcd(a,b)==1) adj[a-1]|=1ULL<<(b-1);}
  // classes
  int rr[64]; ncls=0; memset(mult,0,sizeof mult);
  for(int x=1;x<=n;x++){int r=rad(x),k;for(k=0;k<ncls;k++)if(rr[k]==r)break; if(k==ncls)rr[ncls++]=r; cls[x-1]=k; members[k][mult[k]++]=x-1;}
  if(nosym){ /* each vertex own class: remap */ ncls=n; for(int x=0;x<n;x++){cls[x]=x;mult[x]=1;members[x][0]=x;} }
  if(getenv("HD"))HD=atoi(getenv("HD"));if(getenv("PB"))PB=atoi(getenv("PB"));if(getenv("CAP"))CAP=atol(getenv("CAP"));
  int bud=N-1+boff; if(getenv("BUD")) bud=atoi(getenv("BUD"));
  for(int m=mlo;m<=mhi;m++){
    L=2*m+1; alive=(n==64)?~0ULL:((1ULL<<n)-1); if(getenv("WMASK")) alive&=strtoull(getenv("WMASK"),0,10); frozen=0; memset(dd,0,sizeof dd); nodes=0;
    int r=solve(bud);
    printf("n=%d N=%d bud=%d m=%d: %s nodes=%llu\n",n,N,bud,m,r?"KILLABLE":"none",(unsigned long long)nodes); fflush(stdout);
  }
}
