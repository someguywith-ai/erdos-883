// Exhaustive check: for every A subset of [n] with |A| = f(n)+1 (f(n)=n-#units), does coprime-graph G(A)
// contain C_{2m+1} for all m=1..floor(n/6)?  usage: brute n part nparts
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
typedef uint64_t u64;
static u64 adj[64]; static int n;
static int gcd(int a,int b){while(b){int t=a%b;a=b;b=t;}return a;}
static int dfs(int s,int v,int len,u64 allowed,int L){
  if(len==L) return (adj[v]>>s)&1;
  u64 c=adj[v]&allowed;
  while(c){int w=__builtin_ctzll(c); c&=c-1; if(dfs(s,w,len+1,allowed&~(1ULL<<w),L)) return 1;}
  return 0;
}
static int hascycle(u64 M,int L){
  u64 rem=M;
  while(rem){int s=__builtin_ctzll(rem); rem&=rem-1;
    // cycle with minimum vertex s: other vertices > s
    u64 allowed=M&~((2ULL<<s)-1);
    u64 c=adj[s]&allowed;
    while(c){int w=__builtin_ctzll(c); c&=c-1; if(dfs(s,w,2,allowed&~(1ULL<<w),L)) return 1;}
  }
  return 0;
}
int main(int argc,char**argv){
  n=atoi(argv[1]); int part=atoi(argv[2]),parts=atoi(argv[3]);
  int N=0; for(int x=1;x<=n;x++) if(gcd(x,6)==1) N++;
  int sz=n-N+1, q=n/6;
  for(int a=1;a<=n;a++){adj[a-1]=0; for(int b=1;b<=n;b++) if(a!=b&&gcd(a,b)==1) adj[a-1]|=1ULL<<(b-1);}
  u64 M=(1ULL<<sz)-1, last=1ULL<<n; u64 idx=0,cnt=0,bad=0; u64 maxm=0;
  while(M<last){
    if(idx%parts==part){
      cnt++;
      for(int m=1;m<=q;m++){
        if(!hascycle(M,2*m+1)){ bad++; if(bad<=5){printf("COUNTEREXAMPLE n=%d m=%d A=",n,m);for(int i=0;i<n;i++)if(M>>i&1)printf("%d ",i+1);printf("\n");} break;}
      }
    }
    idx++;
    u64 c=M&-M, r=M+c; M=(((r^M)>>2)/c)|r;
  }
  printf("n=%d |A|=%d (f=%d) q=%d part %d/%d: checked %llu subsets, failures %llu\n",n,sz,n-N,q,part,parts,(unsigned long long)cnt,(unsigned long long)bad);
  return 0;
}
