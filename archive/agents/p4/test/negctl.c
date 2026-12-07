// P4 negative control: enumerate family-C UU j0=2 boxes directly (single m, w=rhi-rlo>=1) at one n (mode E or P),
// and count how often the original pad (klo) passes vs the fixed pad (klo-1). Shows the fix is live and how much it bites.
#define main crit_main
#include "../crit_fixed.c"
#undef main
int main(int argc,char**argv){
  mode=(argv[1][0]=='P'); int nn=atoi(argv[2]); NMAXG=nn+10; initP5();
  spf=calloc(NMAXG+1,sizeof(int)); for(int i=2;i<=NMAXG;i++) if(!spf[i]) for(int j=i;j<=NMAXG;j+=i) if(!spf[j]) spf[j]=i;
  rhoAll=malloc(sizeof(double)*(NMAXG+1)); for(int x=1;x<=NMAXG;x++){ int P[16]; int w=primes5(x,P);
      for(int a=0;a<w;a++) for(int b=a+1;b<w;b++) if(P[b]<P[a]){int t=P[a];P[a]=P[b];P[b]=t;}
      double r=1; for(int i=0;i<w;i++) r*=(1.0-1.0/P[i]); rhoAll[x]=r; }
  uval=malloc(sizeof(int)*(NMAXG/3+10)); tval=malloc(sizeof(int)*(NMAXG/6+10)); urho=malloc(sizeof(double)*(NMAXG/3+10)); trho=malloc(sizeof(double)*(NMAXG/6+10));
  lam=malloc(sizeof(ll)*(NMAXG/3+100)); hist=malloc(sizeof(int)*(NMAXG+1000));
  n=nn; setup_lists(); if(!mode) build_tables(); N_b=N; NT_b=NT; shU=0; NTc=NT; NThi=NT; nL=n; Wh=W1; rminU=urho[1]; rminT=trho[1];
  eE=(2.0/3.0)*(double)(1<<W2); eEv=0.5*(double)(1<<W2); eT=0.5*(double)(1<<W2);
  long tot=0,o=0,f=0,lost=0,eo=0,ef=0,elost=0; int step=argc>3?atoi(argv[3]):1;
  for(int D=0;D<N;D+=step) for(int rlo=0;rlo<=NT;rlo+=step) for(int w=1;w<=4;w++){ int rhi=rlo+w; if(rhi>NT||D+rhi+1>N) continue; int klo=D+rlo+1; if(klo<2) continue;
    for(int m=w+2;m<=Mq;m+=step){ int t0=m-1; if(t0>NTc-rlo) continue; tot++;
      PADORIG=1; int a=eval_diag_coarse(1,2,t0,klo,rlo,rhi,D); int ea=eval_diag(1,2,t0,klo,rlo,rhi,D);
      PADORIG=0; int b=eval_diag_coarse(1,2,t0,klo,rlo,rhi,D); int eb=eval_diag(1,2,t0,klo,rlo,rhi,D);
      o+=a; f+=b; lost+=(a&&!b); eo+=ea; ef+=eb; elost+=(ea&&!eb); if(b&&!a){printf("IMPOSSIBLE fixed>orig\n");} } }
  printf("%c n=%d UU j0=2 diag boxes tried=%ld | coarse: orig pass=%ld fixed pass=%ld lost=%ld | exact: orig=%ld fixed=%ld lost=%ld\n",mode?'P':'E',n,tot,o,f,lost,eo,ef,elost);
  return 0; }
