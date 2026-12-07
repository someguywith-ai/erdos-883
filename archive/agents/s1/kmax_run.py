import subprocess,re
from fractions import Fraction as Fr
exec(open('bisect_n.py').read().split('if __name__')[0])
for km in ['1/10','1/5','3/10']:
    print('kmax',km,'n=140317',ok(140317,km),flush=True)
