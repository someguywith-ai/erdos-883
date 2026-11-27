/* Local Conjecture LC(m): window W=[x+1,x+6m], B subset W, |B|=4m+1 => C_{2m+1} in coprime graph of B.
   m=2: exhaustive over x mod 2310 (primes<12) and all 9-subsets.  usage: lc_test m X  (x in [0,X)) */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
static int g(long a,long b){while(b){long t=a%b;a=b;b=t;}return (int)a;}
int L,m,adj[64][64],K;
int path[64],used[64];
int dfs(int start,int v,int depth,int *S,int ns){ /* cycle of length K through start (min index) */
  if(depth==K) return adj[v][start];
  for(int i=0;i<ns;i++){int w=S[i]; if(used[w]||w<=start) continue; if(!adj[v][w]) continue;
    used[w]=1; if(dfs(start,w,depth+1,S,ns)){used[w]=0;return 1;} used[w]=0;}
  return 0;}
int hascyc(int *S,int ns){ for(int i=0;i<ns;i++){int s=S[i]; used[s]=1; if(dfs(s,s,1,S,ns)){used[s]=0;return 1;} used[s]=0;} return 0;}
int main(int c,char**v){ m=atoi(v[1]); long X=atol(v[2]); L=6*m; K=2*m+1; int need=4*m+1; long bad=0,tot=0;
 for(long x=0;x<X;x++){
  for(int i=0;i<L;i++)for(int j=0;j<L;j++) adj[i][j]=(i!=j)&&g(x+1+i,x+1+j)==1;
  /* enumerate subsets of size need via bitmask (L<=30) */
  for(unsigned long M=0; M < (1UL<<L); M++){ if(__builtin_popcountl(M)!=need) continue;
    int S[64],ns=0; for(int i=0;i<L;i++) if(M>>i&1) S[ns++]=i;
    tot++; if(!hascyc(S,ns)){bad++; if(bad<10){printf("x=%ld B=",x); for(int i=0;i<ns;i++)printf("%ld ",x+1+S[i]); printf("\n");}}
  }}
 printf("m=%d X=%ld tot=%ld bad=%ld\n",m,X,tot,bad);}
