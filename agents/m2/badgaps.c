/* list odd x<=N such that the gap (x,x+d) has no even e in (x,x+d) coprime to x(x+d)
   usage: badgaps N d */
#include <stdio.h>
#include <stdlib.h>
static long g(long a,long b){while(b){long t=a%b;a=b;b=t;}return a;}
int main(int c,char**v){long N=atol(v[1]);int d=atoi(v[2]);long cnt=0;
 for(long x=1;x<=N;x+=2){long y=x+d;int ok=0;
  for(long e=x+1;e<y;e+=2) if(g(e,x)==1&&g(e,y)==1){ok=1;break;}
  if(!ok){cnt++; if(cnt<=12) printf("x=%ld y=%ld x%%6=%ld y%%6=%ld\n",x,y,x%6,y%6);} }
 printf("d=%d N=%ld bad=%ld\n",d,N,cnt);}
