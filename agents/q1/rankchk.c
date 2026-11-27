// Q1: compare rank order by double rho (crit.c style: product over ascending primes) vs exact rational order; min gap between distinct rho.
#include <stdio.h>
#include <stdlib.h>
typedef long long ll; static int M; static int *spf; static ll *rad,*ph; static double *rd;
static int cmpd(const void*a,const void*b){int x=*(int*)a,y=*(int*)b; if(rd[x]<rd[y])return -1; if(rd[x]>rd[y])return 1; return x<y?-1:x>y;}
static int cmpe(const void*a,const void*b){int x=*(int*)a,y=*(int*)b; __int128 l=(__int128)ph[x]*rad[y], r=(__int128)ph[y]*rad[x]; if(l<r)return -1; if(l>r)return 1; return x<y?-1:x>y;}
int main(int c,char**v){ M=atoi(v[1]); spf=calloc(M+1,4); for(int i=2;i<=M;i++) if(!spf[i]) for(int j=i;j<=M;j+=i) if(!spf[j]) spf[j]=i;
 rad=malloc(8*(M+1)); ph=malloc(8*(M+1)); rd=malloc(8*(M+1));
 for(int x=1;x<=M;x++){ int y=x; ll r=1,f=1; double d=1; while(y>1){int p=spf[y]; while(y%p==0)y/=p; if(p>=5){r*=p;f*=p-1;d*=(1.0-1.0/p);} } rad[x]=r;ph[x]=f;rd[x]=d; }
 for(int cls=0;cls<2;cls++){ int n=0; int *a=malloc(4*(M+1)),*b=malloc(4*(M+1));
  for(int x=1;x<=M;x++){ int r=x%6; if(cls==0?(r==1||r==5):(r==3)){a[n]=x;b[n]=x;n++;} }
  qsort(a,n,4,cmpd); qsort(b,n,4,cmpe); int diff=0; for(int i=0;i<n;i++) if(a[i]!=b[i]) diff++;
  double mingap=1; int ties=0; for(int i=1;i<n;i++){ double g=rd[b[i]]-rd[b[i-1]]; if(rad[b[i]]==rad[b[i-1]]){ if(g!=0) printf("tie with different doubles!\n"); ties++; } else { if(g<=0) printf("ORDER INVERSION %d %d\n",b[i-1],b[i]); if(g<mingap) mingap=g; } }
  printf("class %s n=%d size=%d rank-diff=%d ties(same rad)=%d min gap distinct rho=%.3e\n",cls?"T":"U",M,n,diff,ties,mingap); }
 return 0; }
