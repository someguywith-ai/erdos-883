// independent: exists D subset W, |D|<=bud, with no C_L in G(W\D)?  usage: brute2 n bud m Wmask
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
typedef uint64_t u64; static u64 adj[64]; static int n;
static int gcd(int a,int b){while(b){int t=a%b;a=b;b=t;}return a;}
static int dfs(int s,int v,int len,u64 al,int L){ if(len==L) return (adj[v]>>s)&1; u64 c=adj[v]&al; while(c){int w=__builtin_ctzll(c);c&=c-1; if(dfs(s,w,len+1,al&~(1ULL<<w),L))return 1;} return 0;}
static int hc(u64 M,int L){u64 rem=M; while(rem){int s=__builtin_ctzll(rem);rem&=rem-1;u64 al=M&~((2ULL<<s)-1);u64 c=adj[s]&al;while(c){int w=__builtin_ctzll(c);c&=c-1;if(dfs(s,w,2,al&~(1ULL<<w),L))return 1;}}return 0;}
int main(int c,char**v){n=atoi(v[1]);int bud=atoi(v[2]),m=atoi(v[3]);u64 W=strtoull(v[4],0,10);
 for(int a=1;a<=n;a++){adj[a-1]=0;for(int b=1;b<=n;b++)if(a!=b&&gcd(a,b)==1)adj[a-1]|=1ULL<<(b-1);}
 // enumerate subsets D of W by submask
 u64 D=W; int found=0; while(1){ if(__builtin_popcountll(D)<=bud){ if(!hc(W&~D,2*m+1)){found=1;break;} } if(!D)break; D=(D-1)&W; }
 printf("%s\n",found?"KILLABLE":"none");}
