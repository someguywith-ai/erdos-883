// brute force: usage bf n WMASK bud m  -> KILLABLE/none by enumerating all D subset W with |D|==min(bud,|W|)
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
typedef uint64_t u64;
static int n,L; static u64 adj[64];
static int gcd(int a,int b){while(b){int t=a%b;a=b;b=t;}return a;}
static int rec(int s,int v,int len,u64 rem,u64 G){ // simple cycle through s using vertices > s in G
  if(len==L) return (adj[v]>>s)&1;
  u64 c=adj[v]&rem&G;
  while(c){int w=__builtin_ctzll(c);c&=c-1; if(rec(s,w,len+1,rem&~(1ULL<<w),G)) return 1;}
  return 0;}
static int hascyc(u64 G){
  u64 r=G; while(r){int s=__builtin_ctzll(r); r&=r-1; u64 hi=G&~((2ULL<<s)-1); u64 c=adj[s]&hi;
    while(c){int w=__builtin_ctzll(c);c&=c-1; if(rec(s,w,2,hi&~(1ULL<<w),G)) return 1;}}
  return 0;}
int main(int argc,char**argv){
  n=atoi(argv[1]); u64 W=strtoull(argv[2],0,10); int bud=atoi(argv[3]); int m=atoi(argv[4]); L=2*m+1;
  for(int a=1;a<=n;a++){adj[a-1]=0;for(int b=1;b<=n;b++)if(a!=b&&gcd(a,b)==1)adj[a-1]|=1ULL<<(b-1);}
  int idx[64],k=0; for(int i=0;i<n;i++) if((W>>i)&1) idx[k++]=i;
  if(bud>k) bud=k;
  // enumerate subsets of size bud (Gosper) of k elements
  u64 s=(bud==0)?0:((1ULL<<bud)-1), lim=1ULL<<k; int killable=0;
  while(1){
    u64 D=0; for(int i=0;i<k;i++) if((s>>i)&1) D|=1ULL<<idx[i];
    if(!hascyc(W&~D)){killable=1;break;}
    if(bud==0) break;
    u64 c=s&-s, r=s+c; s=(((r^s)>>2)/c)|r; if(s>=lim) break;
  }
  puts(killable?"KILLABLE":"none"); return 0;}
