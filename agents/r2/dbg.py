import sys
sys.argv=['x','31','0.10','4.64e-6']
exec(open('cert_explicit.py').read().split("if __name__")[0])
exec(open('certify_883_bulk.py').read().split('worst=(9')[0].split('def marg')[1].join(['def marg','']) if False else '')
src=open('certify_883_bulk.py').read()
exec('def marg'+src.split('def marg')[1].split('worst=(9')[0])
kl,rh,c=0.55,0.0,0.95; muh=c+h; kh=kl+h; d=kh-rh; dE=min(d,2); dS=min(d-dE,1)
rs=Q(UV,UC,kl-1e-9)
for j in np.linspace(0,0.55,12):
    b=marg(kl,rh,dE,dS,muh,j)
    m=[]
    for kind,p in (('TU',best_x(rs,rh)),('UU',best_y(kl,rs))):
        if p is None or (kind=='UU' and j<2/Q0): continue
        for o in (0,1):
            it=build(kind,kl,rh,dE,dS,muh,j,rs,p,p,o)
            if it: m.append((round(hall(it),3),kind,o))
    print(round(j,3),b,m)
