/* Exhaustive check, up to twin classes (same radical => identical coprime neighbourhoods; 1 is its own class).
   For every count vector c (0<=c_r<=|class r|) with sum f(n)+1, and every 1<=m<=n/6+extra,
   decide whether a closed walk of length 2m+1 on classes exists using class r at most c_r times with
   consecutive classes coprime (== a C_{2m+1} on distinct integers). Monotone pruning: a branch is closed
   as soon as the partial set already has all pending cycle lengths (supersets inherit cycles).
   Usage: exh n extra [mode]  mode 0 = all sets; mode 1 = only count failing vectors (print first few) */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
static int n, K, target, mmax;
static int rads[200], sz[200], suffix[201], adj[200][200];
static int cnt[200];
static long long checks=0, leaves=0, nodes=0, fails=0;
static int gcd(int a,int b){while(b){int t=a%b;a=b;b=t;}return a;}
static int rad(int x){int r=1;for(int p=2;p*p<=x;p++) if(x%p==0){r*=p;while(x%p==0)x/=p;} if(x>1)r*=x;return r;}
/* cycle search */
static int act[200], na, use_[200], L, start, dist[200], ranks[200];
static long long budget; static int aborted;
static int availOdd, avail3;
static int dfs(int v,int depth){
  nodes++; if(--budget<0){aborted=1;return 0;}
  { int r=L-depth; if(availOdd < r/2 || avail3 < r/2) return 0; }
  if(depth==L) return adj[v][start];
  for(int t=0;t<na;t++){int w=act[t];
    if(ranks[w]<ranks[start]) continue;
    if(use_[w]>=cnt[w]||!adj[v][w]) continue;
    if(dist[w]> L-depth) continue; /* need to get back to start in remaining L-depth steps */
    int ow=rads[w]&1, tw=(rads[w]%3!=0);
    use_[w]++; availOdd-=ow; avail3-=tw;
    int ok=dfs(w,depth+1);
    use_[w]--; availOdd+=ow; avail3+=tw;
    if(ok) return 1; }
  return 0;
}
static int hascycle(int len){
  na=0; int tot=0;
  for(int i=0;i<K;i++) if(cnt[i]>0){act[na++]=i;tot+=cnt[i];}
  if(tot<len) return 0;
  /* bipartite check */
  int col[200]; for(int i=0;i<K;i++) col[i]=-1;
  int bip=1, st[200], sp;
  for(int a=0;a<na&&bip;a++){int s=act[a]; if(col[s]>=0) continue; col[s]=0; sp=0; st[sp++]=s;
    while(sp&&bip){int v=st[--sp]; for(int b=0;b<na;b++){int w=act[b]; if(!adj[v][w]) continue;
      if(col[w]<0){col[w]=1-col[v];st[sp++]=w;} else if(col[w]==col[v]){bip=0;break;}}}}
  if(bip) return 0;
  L=len;
  /* order: by weighted degree desc; ranks */
  int deg[200]; for(int a=0;a<na;a++){int v=act[a];deg[v]=0;for(int b=0;b<na;b++) if(adj[v][act[b]]) deg[v]+=cnt[act[b]];}
  for(int a=1;a<na;a++){int x=act[a],b=a-1; while(b>=0&&deg[act[b]]<deg[x]){act[b+1]=act[b];b--;} act[b+1]=x;}
  for(int a=0;a<na;a++) ranks[act[a]]=a;
  for(int a=0;a<na;a++){
    start=act[a];
    /* BFS distances to start within classes of rank >= a (unweighted) */
    for(int b=0;b<na;b++) dist[act[b]]=1000;
    int q[200],h=0,t=0; dist[start]=0; q[t++]=start;
    while(h<t){int v=q[h++]; for(int b=a;b<na;b++){int w=act[b]; if(adj[v][w]&&dist[w]>dist[v]+1){dist[w]=dist[v]+1;q[t++]=w;}}}
    memset(use_,0,sizeof(use_)); use_[start]=1;
    availOdd=0; avail3=0;
    for(int b=a;b<na;b++){int w=act[b]; int c=cnt[w]-(w==start); if(rads[w]&1) availOdd+=c; if(rads[w]%3) avail3+=c;}
    if(dfs(start,1)) return 1;
    if(aborted) return 0;
  }
  return 0;
}

/* chk: reads lines "n k r1 c1 r2 c2 ... rk ck" (radical classes with counts); prints, for each line,
   the list of m in [1, n/6] for which no C_{2m+1} exists (empty = all present). */
int main(){
  int k;
  while(scanf("%d %d",&n,&k)==2){
    K=k; for(int i=0;i<k;i++){ if(scanf("%d %d",&rads[i],&cnt[i])!=2) return 1; }
    for(int a=0;a<K;a++) for(int b=0;b<K;b++) adj[a][b]=(a!=b&&gcd(rads[a],rads[b])==1);
    printf("missing:");
    for(int m=1;m<=n/6;m++){ budget=1LL<<62; aborted=0; if(!hascycle(2*m+1)) printf(" %d",m); }
    printf("\n"); fflush(stdout);
  }
  return 0;
}
