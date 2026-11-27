// naive: min |D| (D subset [n]) so that G([n]\D) has no C_L ; enumerates all subsets by size
#include <stdio.h>
#include <stdlib.h>
typedef unsigned long long u64; int n; u64 adj[40];
int g(int a,int b){while(b){int t=a%b;a=b;b=t;}return a;}
int dfs(int s,int v,int len,int L,u64 al){ // s smallest vertex of cycle
  if(len==L) return (adj[v]>>s)&1;
  u64 c=adj[v]&al; while(c){int w=__builtin_ctzll(c);c&=c-1; if(dfs(s,w,len+1,L,al&~(1ULL<<w)))return 1;} return 0;}
int hasc(u64 M,int L){ u64 r=M; while(r){int s=__builtin_ctzll(r);r&=r-1; u64 al=M&~((2ULL<<s)-1)&M; // vertices > s
   u64 c=adj[s]&al; while(c){int w=__builtin_ctzll(c);c&=c-1; if(dfs(s,w,2,L,al&~(1ULL<<w)))return 1;}} return 0;}
int main(int ac,char**av){n=atoi(av[1]);int m=atoi(av[2]);int L=2*m+1;
 for(int a=1;a<=n;a++){adj[a-1]=0;for(int b=1;b<=n;b++)if(a!=b&&g(a,b)==1)adj[a-1]|=1ULL<<(b-1);}
 u64 full=(1ULL<<n)-1;
 for(int b=0;b<=n;b++){ // all subsets of size b via Gosper
   if(b==0){ if(!hasc(full,L)){printf("%d\n",0);return 0;} continue;}
   u64 D=(1ULL<<b)-1; while(D<=full){ if(!hasc(full&~D,L)){printf("%d\n",b);return 0;}
     u64 c=D&-D,r=D+c; D=(((r^D)>>2)/c)|r; if(r>full) break; }
 }
 printf("%d\n",n);}
