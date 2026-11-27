import sys, math
sys.argv=[sys.argv[0],"300000"]
sys.path.insert(0,"/home/user/erdos883/agents/t2b")
from rankin import *
# B(1/2,70) = 2^-70 Pi(70) ; B(1/2, 68.59) 
for a in (70,68.5921):
    v=iv.mpf(a)*iv.log(iv.mpf(1)/2)+logPi(a,5)
    print("alpha",a,"B(1/2,alpha) <=",float(iv.exp(v).b))
