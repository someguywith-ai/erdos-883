/* P3: exhaustive check that every A subset [n] with |A|=f(n)+1 has 3 pairwise coprime elements.
   Equivalent: min hitting set of coprime triangles in [n] has size >= N = n - f(n).
   DFS branching on an unhit triangle, budget N-1; prune with greedy disjoint-triangle packing.
   Control run: budget N must succeed (deleting all units is a hitting set). */
#include <stdio.h>
#include <stdlib.h>
int n, nt; int T[200000][3]; int del[64]; long nodes;
int g(int a,int b){while(b){int t=a%b;a=b;b=t;}return a;}
int pack(void){ /* greedy disjoint unhit triangles */
  static int used[64]; int c=0; for(int i=1;i<=n;i++)used[i]=0;
  for(int i=0;i<nt;i++){int a=T[i][0],b=T[i][1],d=T[i][2];
    if(del[a]||del[b]||del[d]||used[a]||used[b]||used[d])continue; used[a]=used[b]=used[d]=1;c++;}
  return c;}
int dfs(int budget){ nodes++;
  int first=-1; for(int i=0;i<nt;i++){if(!del[T[i][0]]&&!del[T[i][1]]&&!del[T[i][2]]){first=i;break;}}
  if(first<0) return 1; if(budget==0) return 0; if(pack()>budget) return 0;
  for(int z=0;z<3;z++){int v=T[first][z]; del[v]=1; int r=dfs(budget-1); del[v]=0; if(r) return 1;}
  return 0;}
int main(int argc,char**argv){ int lo=atoi(argv[1]),hi=atoi(argv[2]);
  for(n=lo;n<=hi;n++){ nt=0;
    /* order triangles with large vertices first: tends to find 'hard' triangles (small vertices like 1 are hubs) */
    for(int a=n;a>=1;a--)for(int b=a-1;b>=1;b--)if(g(a,b)==1)for(int c=b-1;c>=1;c--)if(g(a,c)==1&&g(b,c)==1){T[nt][0]=a;T[nt][1]=b;T[nt][2]=c;nt++;}
    int f=n/2+n/3-n/6, N=n-f; for(int i=0;i<=n;i++)del[i]=0;
    nodes=0; int r=dfs(N-1); long n1=nodes; nodes=0; int rc=dfs(N); 
    printf("n=%d f=%d N=%d triangles=%d : hitting set of size<=N-1 %s (nodes %ld); control budget N %s\n",n,f,N,nt,r?"EXISTS (FAIL)":"none",n1,rc?"found":"NOT FOUND");
    fflush(stdout);} }
