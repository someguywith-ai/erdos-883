import sys; sys.argv=[sys.argv[0]]+sys.argv[1:]
from cell_test import *
import cell_test as C
w={'T':-99,'B':-99}
for s in range(int(sys.argv[1]),int(sys.argv[2])):
    x,fam,M,N=C.hill(s,1500); w[fam]=max(w[fam],float(x))
print('hill-climb max X per family:',w)
