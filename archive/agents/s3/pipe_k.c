// S3: C port of agents/t3/pipeline.py check_n (tlink=True) + worst_margin. Bit-for-bit semantics.
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <math.h>
#include <stdint.h>
typedef long long ll;
#define EXTRA 3
static int NMAX = 360000;
static uint64_t *MASK; static int *spf; static uint32_t (*PS)[6]; static unsigned char *OM; static double *RHO;
static int *gU, *gT; static int gNU, gNT; // global sorted orders (rho asc, value asc)
static int cmp_rho(const void*a,const void*b){int x=*(int*)a,y=*(int*)b; if(RHO[x]<RHO[y])return -1; if(RHO[x]>RHO[y])return 1; return x<y?-1:(x>y);}
static void init(){
  spf=calloc(NMAX+1,sizeof(int)); PS=calloc(NMAX+1,sizeof(*PS)); OM=calloc(NMAX+1,1); RHO=malloc((NMAX+1)*sizeof(double));
  for(int i=2;i<=NMAX;i++) if(!spf[i]) for(int j=i;j<=NMAX;j+=i) if(!spf[j]) spf[j]=i;
  RHO[0]=0; RHO[1]=1.0;
  for(int x=1;x<=NMAX;x++){ int c=x; while(c%2==0)c/=2; while(c%3==0)c/=3; double r=1.0; int cnt=0;
    while(c>1){ int p=spf[c]; PS[x][cnt++]=p; r*=(1.0-1.0/(double)p); while(c%p==0)c/=p; }
    OM[x]=cnt; if(x>=1) RHO[x]=r; }
  MASK=calloc(NMAX+1,8); for(int x=1;x<=NMAX;x++) for(int i=0;i<OM[x];i++) MASK[x]|=1ULL<<(PS[x][i]%64);
  gU=malloc(NMAX*sizeof(int)); gT=malloc(NMAX*sizeof(int)); gNU=gNT=0;
  for(int x=1;x<=NMAX;x++){ if(x%2==1&&x%3!=0) gU[gNU++]=x; if(x%6==3) gT[gNT++]=x; }
  qsort(gU,gNU,sizeof(int),cmp_rho); qsort(gT,gNT,sizeof(int),cmp_rho);
}
static inline ll EN(ll N){return (N+4)/6+(N+2)/6;}
static inline ll TN(ll N){return (N/3+1)/2;}
// ---- gamma ----
static ll g_n; static int g_kind; static int g_pr[16]; static int g_np;
static ll grec(int i, ll D, int sign){
  if(i==g_np){ ll v; if(g_kind==0) v=g_n/(2*D); else if(g_kind==1) v=EN(g_n/D); else v=TN(g_n/D); return sign*v; }
  ll s=grec(i+1,D,sign);
  if(D*g_pr[i]<=g_n) s+=grec(i+1,D*g_pr[i],-sign);
  return s;
}
typedef struct {ll key; ll val;} HE;
static HE *ht; static size_t htcap=0, htcnt=0;
static void ht_clear(){ if(htcnt){ memset(ht,0xff,htcap*sizeof(HE)); htcnt=0; } }
static void ht_init(size_t cap){ htcap=cap; ht=malloc(cap*sizeof(HE)); memset(ht,0xff,cap*sizeof(HE)); htcnt=0; }
static ll gam(int kind,int a,int b){ // kind 0 ev,1 E,2 T
  if(a>b){int t=a;a=b;b=t;}
  ll key=(((ll)a<<22)|b)*4+kind; size_t h=(size_t)((key*0x9E3779B97F4A7C15ULL)>>20)&(htcap-1);
  while(ht[h].key!=-1){ if(ht[h].key==key) return ht[h].val; h=(h+1)&(htcap-1);}  
  g_np=0; for(int i=0;i<OM[a];i++) g_pr[g_np++]=PS[a][i];
  for(int i=0;i<OM[b];i++){ int p=PS[b][i],d=0; for(int j=0;j<OM[a];j++) if((int)PS[a][j]==p) d=1; if(!d) g_pr[g_np++]=p; }
  g_kind=kind; ll v=grec(0,1,1);
  if(htcnt*2>htcap){ // grow
    size_t oc=htcap; HE*old=ht; ht_init(oc*2);
    for(size_t i=0;i<oc;i++) if(old[i].key!=-1){ size_t hh=(size_t)((old[i].key*0x9E3779B97F4A7C15ULL)>>20)&(htcap-1); while(ht[hh].key!=-1) hh=(hh+1)&(htcap-1); ht[hh]=old[i]; htcnt++; }
    free(old); h=(size_t)((key*0x9E3779B97F4A7C15ULL)>>20)&(htcap-1); while(ht[h].key!=-1) h=(h+1)&(htcap-1);
  }
  ht[h].key=key; ht[h].val=v; htcnt++; return v;
}
// ---- ctx ----
typedef struct { ll n,q,N,nT,nE; int *U,*Tord; double *RU,*RT,*ET; unsigned char *WU,*WT; } Ctx;
static unsigned *hist; static ll histcap=0;
static double P2[64];
// bridge cache per k
typedef struct { int j; int len; double *A,*B; } BC;
static BC bc[128]; static int nbc=0, bck=-1;
static void bc_clear(){ for(int i=0;i<nbc;i++){free(bc[i].A);free(bc[i].B);} nbc=0; }
static inline int seqidx(int i,int m){ return (i&1)? (i-1)/2 : m-1-i/2; }
static BC* bc_get(Ctx*c,int k,int j){
  if(k!=bck){ bc_clear(); bck=k; }
  for(int i=0;i<nbc;i++) if(bc[i].j==j) return &bc[i];
  if(nbc>=128){ bc_clear(); }
  BC*e=&bc[nbc++]; e->j=j; e->len=j-1; e->A=malloc(sizeof(double)*(j>1?j-1:1)); e->B=malloc(sizeof(double)*(j>1?j-1:1));
  int off=k-j; double nn=(double)c->n, nt=(double)c->nT;
  for(int i=0;i<j-1;i++){ int a=off+seqidx(i,j), b=off+seqidx(i+1,j);
    double rr=c->RU[a]*c->RU[b]; double p2=P2[c->WU[a]+c->WU[b]];
    e->A[i]=nn*rr/2.0-p2; e->B[i]=nt*rr-p2; }
  return e;
}
#define INVALID (-(1LL<<60))
#define BIGV (1LL<<50)
static ll XCLIP;
// returns min_s(LB_(s)-s) (BIGV if no demands) or INVALID
static ll lemmaG(Ctx*c,int k,int r,int m,int j){
  ll n=c->n; ll D=k-1-r; ll DE=D<c->nE?D:c->nE; ll t=m+1-j; ll TA=c->nT-r;
  if(t<0||t>TA||j<1||j>k) return INVALID;
  ll ndem=(j-1)+(t>=2?t-1:0); if(ndem==0) return BIGV;
  ll cap=ndem+EXTRA; ll C=cap+XCLIP; if(C+1>histcap){histcap=C*2+16; hist=realloc(hist,histcap*sizeof(unsigned)); memset(hist,0,histcap*sizeof(unsigned));}
  double Cd=(double)C;
  ll touched_lo=C+1, touched_hi=-1;
  if(j>=2){ BC*e=bc_get(c,k,j); int off=k-j; double Dd=(double)D, rd=(double)r, td=(double)t; int L=j-1;
    for(int b0=0;b0<L;b0+=64){ int nb=L-b0<64?L-b0:64; int cc=0; double sv[64];
      const double*A=e->A+b0; const double*B=e->B+b0;
      for(int u=0;u<nb;u++){ double x=A[u]-Dd; x=x<0?0:x; double y=(B[u]-rd)-td; y=y<0?0:y; double v=x+y; sv[u]=v; cc+=(v<Cd); }
      if(!cc) continue;
      for(int u=0;u<nb;u++){ if(!(sv[u]<Cd)) continue; int i=b0+u; ll lb=(ll)floor(sv[u]);
        if(lb<cap){ int a=c->U[off+seqidx(i,j)], bb=c->U[off+seqidx(i+1,j)];
          ll g=gam(0,a,bb)-D; if(g<0)g=0; ll gt=gam(2,a,bb)-r-t; if(gt<0)gt=0; lb=g+gt; }
        if(lb<C){ hist[lb]++; if(lb<touched_lo)touched_lo=lb; if(lb>touched_hi)touched_hi=lb; } } } }
  if(t>=2){ int off=c->nT-r-t; double ne=(double)c->nE, DEd=(double)DE; int L=(int)t-1;
    const double*R=c->RT+off; const double*E=c->ET+off;
    for(int par=0;par<2;par++){ int cnt= par==0? (L+1)/2 : L/2;
      for(int h0=0;h0<cnt;h0+=64){ int nb=cnt-h0<64?cnt-h0:64; int cc=0; double sv[64];
        if(par==0){ for(int u=0;u<nb;u++){ int h=h0+u; double rr=R[t-1-h]*R[h]; double p2=2.0*E[t-1-h]*E[h]; double x=(ne*rr-p2)-DEd; x=x<0?0:x; sv[u]=x; cc+=(x<Cd);} }
        else { for(int u=0;u<nb;u++){ int h=h0+u; double rr=R[h]*R[t-2-h]; double p2=2.0*E[h]*E[t-2-h]; double x=(ne*rr-p2)-DEd; x=x<0?0:x; sv[u]=x; cc+=(x<Cd);} }
        if(!cc) continue;
        for(int u=0;u<nb;u++){ if(!(sv[u]<Cd)) continue; int h=h0+u; ll lb=(ll)floor(sv[u]);
          if(lb<cap){ int ia= par==0? t-1-h : h, ib= par==0? h : t-2-h; ll g=gam(1,c->Tord[off+ia],c->Tord[off+ib])-DE; if(g<0)g=0; lb=g; }
          if(lb<C){ hist[lb]++; if(lb<touched_lo)touched_lo=lb; if(lb>touched_hi)touched_hi=lb; } } } } }
  ll cum=0, mn=BIGV; for(ll v=touched_lo;v<=touched_hi;v++) if(hist[v]){ cum+=hist[v]; if(v-cum<mn) mn=v-cum; hist[v]=0; }
  if(C-ndem<mn) mn=C-ndem;
  return mn;
}
static inline int cop(int a,int b){ if(!(MASK[a]&MASK[b])) return 1; while(b){int t=a%b;a=b;b=t;} return a==1; }
// defect: returns 0 none, 1 TU, 2 UU
static int cl_k=-1; static int cl_n[40]; static int cl_ui[40][40]; static unsigned char cl_done[40];
static void cl_get(Ctx*c,int k,int ai){
  if(cl_k!=k){ cl_k=k; memset(cl_done,0,40); }
  if(cl_done[ai]) return; int a_=c->U[k-1-ai]; int nc=0;
  for(int ui=0;ui<k&&nc<40;ui++){ int up=c->U[k-1-ui]; if(cop(up,a_)) cl_ui[ai][nc++]=ui; }
  cl_n[ai]=nc; cl_done[ai]=1; }
static int defect(Ctx*c,int k,int r,int tpos,int jj){
  ll n=c->n; ll D=k-1-r; ll DE=D<c->nE?D:c->nE; ll TA=c->nT-r;
  int ustar=c->U[k-1]; int u2=k>=2?c->U[k-2]:0;
  if(tpos&&TA>0&&k>=2){
    ll lk=gam(0,ustar,u2)-D;
    if(lk>=EXTRA){ int tried=0;
      for(ll ti=TA-1;ti>=0;ti--){ if(tried>=60)break; int tau=c->Tord[ti];
        if(cop(ustar,tau)){ tried++; if(gam(1,ustar,tau)-DE>=EXTRA) return 1; } } } }
  if(jj<2||k<2) return 0;
  int memo1[256]; for(int i=0;i<256;i++) memo1[i]=-2; struct {int w,c1,res;} memo2[512]; int nm2=0;
  // Ur[i]=U[k-1-i]
  for(int ai=0;ai<40&&ai<k;ai++){ int a_=c->U[k-1-ai]; int nc=0;
    if(jj>=3){ int any=0; for(int x=0;x<6&&x<k;x++){ int v=c->U[k-1-x]; if(v!=a_ && gam(0,a_,v)-D>=EXTRA){any=1;break;} } if(!any) continue; }
    cl_get(c,k,ai);
    for(int ci=0;ci<cl_n[ai];ci++){ int ui=cl_ui[ai][ci]; int up=c->U[k-1-ui]; nc++;
      int w=-1; if(jj>=3){ for(int x=0;x<6&&x<k;x++){ int v=c->U[k-1-x]; if(v!=a_&&v!=up){w=v;break;} } }
      int ok=1;
      if(w>=0) ok = (gam(0,a_,w)-D>=EXTRA) && (gam(0,up,w)-D>=EXTRA);
      if(ok&&tpos&&TA>0){ int c1=-1,cnt=0;
        if(ui<256 && memo1[ui]!=-2) c1=memo1[ui];
        else { for(ll ti=TA-1;ti>=0&&cnt<80;ti--,cnt++){ int tau=c->Tord[ti]; if(cop(up,tau)&&gam(1,up,tau)-DE>=EXTRA){c1=tau;break;} }
          if(ui<256) memo1[ui]=c1; }
        ok=(c1>=0);
        if(ok&&w>=0){ int c2=0; int key=-1; for(int x=0;x<6&&x<k;x++) if(c->U[k-1-x]==w) key=x;
          int found=0; for(int x=0;x<nm2;x++) if(memo2[x].w==w&&memo2[x].c1==c1){c2=memo2[x].res;found=1;break;}
          if(!found){ cnt=0;
          for(ll ti=TA-1;ti>=0&&cnt<80;ti--,cnt++){ int tau=c->Tord[ti]; if(tau!=c1&&cop(w,tau)&&gam(1,w,tau)-DE>=EXTRA){c2=1;break;} }
          if(nm2<512){memo2[nm2].w=w;memo2[nm2].c1=c1;memo2[nm2].res=c2;nm2++;} }
          ok=c2; } }
      if(ok) return 2; } }
  return 0;
}
// U2
static ll U2f(ll n){
  double lo=n/3.0, hi=n/2.0; ll good=0,tw=0;
  for(int p=(int)lo; p<=(int)hi+1; p++){ if(p<=lo||p>hi||p<2||spf[p]!=p) continue; if(p%15!=7&&p%15!=8) good++;
    int p2=p+2; if(p2<=hi&&p2>lo&&p2<=NMAX&&spf[p2]==p2) tw++; }
  return good-tw;
}
static int cmpll(const void*a,const void*b){ll x=*(ll*)a,y=*(ll*)b;return x<y?-1:x>y;}
static int cmpint(const void*a,const void*b){int x=*(int*)a,y=*(int*)b;return x<y?-1:x>y;}
static ll *kg; static int nkg;
static int KSTRIDE=0, DENSE=0;
static void kgrid(Ctx*c,ll kmin,int nk,ll u2){
  ll N=c->N,n=c->n,q=c->q; static ll *buf=0; if(!buf) buf=malloc(sizeof(ll)*(1<<21)); int nb=0;
  if(KSTRIDE>0) for(ll k=kmin;k<=N;k+=KSTRIDE) buf[nb++]=k;
  for(ll k=kmin;k<=(N<kmin+8?N:kmin+8);k++) buf[nb++]=k;
  double st=(double)(kmin>2?kmin:2), sp=(double)N; double ls=log10(st), lp=log10(sp);
  double div=nk-1, delta=lp-ls, step=delta/div;
  for(int i=0;i<nk;i++){ double y=(double)i*step+ls; if(i==nk-1) y=lp; double v=pow(10.0,y); if(i==0) v=st; if(i==nk-1) v=sp; buf[nb++]=(ll)v; }
  double ln=log((double)n); double nn=(double)n, qq=(double)q, NN=(double)N;
  double sp_[]={nn/(32*ln),nn/(24*ln),nn/(8*ln),nn/ln,qq/4,qq/2,(double)(q-1),(double)q,(double)(q+1),(double)c->nT,(double)(c->nT+1),(double)(N-2),(double)(N-1),(double)N,
    0.1*NN,0.2*NN,0.3*NN,0.4*NN,0.5*NN,0.6*NN,0.7*NN,0.8*NN,0.9*NN};
  for(unsigned i=0;i<sizeof(sp_)/sizeof(double);i++) buf[nb++]=(ll)sp_[i];
  qsort(buf,nb,sizeof(ll),cmpll); nkg=0; kg=realloc(kg,sizeof(ll)*nb);
  for(int i=0;i<nb;i++){ if(buf[i]<kmin||buf[i]>N) continue; if(nkg&&kg[nkg-1]==buf[i]) continue; kg[nkg++]=buf[i]; }
}
static int rgrid_dense(Ctx*c,ll k,ll*out){ ll top=k-1<c->nT?k-1:c->nT; ll b[64]; int nb=0; b[nb++]=0;b[nb++]=1;b[nb++]=2; if(top>=1) b[nb++]=top; if(top>=2) b[nb++]=top-1; if(top>=3) b[nb++]=top-2; for(int i=1;i<24;i++) b[nb++]=top*i/24;
  qsort(b,nb,sizeof(ll),cmpll); int no=0; for(int i=0;i<nb;i++) if(b[i]>=0&&b[i]<=top&&(!no||out[no-1]!=b[i])) out[no++]=b[i]; return no; }
static int rgrid(Ctx*c,ll k,ll*out){ if(DENSE) return rgrid_dense(c,k,out); ll top=k-1<c->nT?k-1:c->nT; ll cand[7]={0,1,top,top/2,top/4,(3*top)/4,top-1}; ll b[7];int nb=0;
  for(int i=0;i<7;i++) if(cand[i]>=0&&cand[i]<=top) b[nb++]=cand[i]; qsort(b,nb,sizeof(ll),cmpll); int no=0; for(int i=0;i<nb;i++) if(!no||out[no-1]!=b[i]) out[no++]=b[i]; return no; }
static int mgrid_dense(Ctx*c,ll*out){ ll q=c->q; ll b[64]; int nb=0; for(int i=1;i<=8;i++) b[nb++]=i; b[nb++]=q;b[nb++]=q-1;b[nb++]=q-2; for(int i=1;i<32;i++) b[nb++]=q*i/32;
  qsort(b,nb,sizeof(ll),cmpll); int no=0; for(int i=0;i<nb;i++) if(b[i]>=1&&b[i]<=q&&(!no||out[no-1]!=b[i])) out[no++]=b[i]; return no; }
static int mgrid(Ctx*c,ll*out){ if(DENSE) return mgrid_dense(c,out); ll q=c->q; ll cand[7]={q,(3*q)/4,q/2,q/4,1,2,3}; ll b[7];int nb=0;
  for(int i=0;i<7;i++) if(cand[i]>=1&&cand[i]<=q) b[nb++]=cand[i]; qsort(b,nb,sizeof(ll),cmpll); int no=0; for(int i=0;i<nb;i++) if(!no||out[no-1]!=b[i]) out[no++]=b[i]; return no; }
static int jcands(Ctx*c,ll k,ll r,ll m,ll*out){
  ll jlo=m+1-(c->nT-r); if(jlo<1)jlo=1; ll jhi=k<m+1?k:m+1; if(jlo>jhi) return 0;
  ll cand[5]={jhi,jlo,(jlo+jhi)/2,(jlo+3*jhi)/4,(3*jlo+jhi)/4}; int no=0;
  for(int i=0;i<5;i++){ int d=0; for(int x=0;x<no;x++) if(out[x]==cand[i]) d=1; if(!d) out[no++]=cand[i]; } return no; }

static Ctx *mk(ll n){
  static Ctx c; static int *U=0,*T=0; static double *RU=0,*RT=0,*ET=0; static unsigned char *WU=0,*WT=0;
  if(!U){ U=malloc(NMAX*sizeof(int)); T=malloc(NMAX*sizeof(int)); RU=malloc(NMAX*sizeof(double)); RT=malloc(NMAX*sizeof(double)); ET=malloc(NMAX*sizeof(double)); WU=malloc(NMAX); WT=malloc(NMAX); }
  int nu=0,nt=0; for(int i=0;i<gNU;i++) if(gU[i]<=n){ U[nu]=gU[i]; RU[nu]=RHO[gU[i]]; WU[nu]=OM[gU[i]]; nu++; }
  for(int i=0;i<gNT;i++) if(gT[i]<=n){ T[nt]=gT[i]; RT[nt]=RHO[gT[i]]; ET[nt]=ldexp(1.0,OM[gT[i]]); WT[nt]=OM[gT[i]]; nt++; }
  c.n=n;c.q=n/6;c.N=nu;c.nT=nt;c.nE=EN(n);c.U=U;c.Tord=T;c.RU=RU;c.RT=RT;c.ET=ET;c.WU=WU;c.WT=WT; return &c; }

int main(int argc,char**argv){
  if(argc<8){fprintf(stderr,"usage: lo hi stride offset nk wm_every out [NMAX]\n");return 1;}
  ll lo=atoll(argv[1]),hi=atoll(argv[2]); int stride=atoi(argv[3]),off=atoi(argv[4]),nk=atoi(argv[5]); ll wm=atoll(argv[6]); FILE*f=fopen(argv[7],"a");
  if(argc>10) DENSE=atoi(argv[10]); if(argc>9) KSTRIDE=atoi(argv[9]); if(argc>8) NMAX=atoi(argv[8]); else if(hi+5<NMAX) NMAX=hi+5; 
  for(int i=0;i<64;i++) P2[i]=ldexp(1.0,i);
  init(); ht_init(1<<16);
  for(ll n=lo+off;n<=hi;n+=stride){
    Ctx*c=mk(n); g_n=n; cl_k=-1; ht_clear(); bck=-1; bc_clear();
    ll u2=U2f(n); ll kB=u2>=0?u2/4:-((-u2+3)/4); ll kmin=kB+1; if(kmin<2)kmin=2;
    kgrid(c,kmin,nk,u2); XCLIP=(3*c->q)/5+16;
    int nfail=0; ll slackmin=BIGV; ll sk=0,sr=0,sm=0; char fl[256]; fl[0]=0; int nfl=0;
    ll wmin=BIGV, wk=0,wr=0,wmm=0;
    ll rs[64], ms[64], js[8];
    int nm=mgrid(c,ms);
    for(int ki=0;ki<nkg;ki++){ ll k=kg[ki]; int nr=rgrid(c,k,rs);
      for(int ri=0;ri<nr;ri++){ ll r=rs[ri]; int dc[2][4]; for(int a=0;a<2;a++)for(int b=0;b<4;b++)dc[a][b]=-1;
        for(int mi=0;mi<nm;mi++){ ll m=ms[mi]; int nj=jcands(c,k,r,m,js); int good=0; int why=0; ll bestsl=0;
          for(int x=0;x<nj;x++){ ll j=js[x]; ll t=m+1-j; int tp=t>=1; int jj=j<3?(int)j:3;
            int *dp=&dc[tp][jj]; if(*dp<0) *dp=defect(c,k,r,tp,jj);
            if(*dp==0){why=1;continue;}
            ll sl=lemmaG(c,k,r,m,j);
            if(sl!=INVALID && sl-EXTRA>=0){good=1;bestsl=sl;break;} why=2; }
          if(good){ if(bestsl<slackmin){slackmin=bestsl;sk=k;sr=r;sm=m;} }
          else { nfail++; if(nfl<3){ snprintf(fl+strlen(fl),60,"(%lld,%lld,%lld,%d)",k,r,m,why); nfl++; } }
          if(wm>0 && n%wm==0){ ll best=-(1LL<<40); for(int x=0;x<nj;x++){ ll sl=lemmaG(c,k,r,m,js[x]); if(sl==INVALID) continue; ll v=sl-EXTRA; if(v>best) best=v; }
            if(best<wmin){wmin=best;wk=k;wr=r;wmm=m;} }
        } } }
    fprintf(f,"%lld %lld %d %d %lld %lld,%lld,%lld %s",n,c->q,nkg,nfail,slackmin,sk,sr,sm,fl[0]?fl:"-");
    if(wm>0&&n%wm==0) fprintf(f," WM %lld %lld,%lld,%lld",wmin+EXTRA,wk,wr,wmm);
    fprintf(f,"\n"); fflush(f);
  }
  return 0; }
