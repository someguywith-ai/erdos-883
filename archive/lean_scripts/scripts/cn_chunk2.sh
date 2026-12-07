#!/bin/bash
# cn_chunk.sh lo hi N cps... : build CnCerts2 certificates lo..hi (retrying failures once),
# regenerate CnMain with checkpoints cps (must include N), build it.
export PATH=$HOME/.elan/bin:$PATH
cd /home/user/erdos883/lean
LOG=/home/user/erdos883/agents/l8/build_log.txt
lo=$1; hi=$2; N=$3; shift 3
exec 9>/home/user/erdos883/agents/l8/out/chunk.lock; flock 9   # one chunk build at a time
echo "chunk $lo-$hi start $(date)" >> $LOG
scripts/cn_build2.sh $lo $hi CnCerts2
for n in $(seq $lo $hi); do
  M=$(printf "N%04d" $n)
  [ -f Erdos883/CnCerts2/$M.lean ] || continue
  [ -f .lake/build/lib/lean/Erdos883/CnCerts2/$M.olean ] && continue
  echo "retry $n" >> $LOG; scripts/cn_build2.sh $n $n CnCerts2
done
echo "chunk $lo-$hi certs done $(date)" >> $LOG
python3 scripts/cn_main.py $N "$@" || { echo "cn_main FAIL" >> $LOG; exit 1; }
s=$(date +%s)
if nice -n 10 lake build Erdos883.CnMain > /home/user/erdos883/agents/l8/out/cnmain_$N.out 2>&1; then
  echo "CnMain $N OK $(( $(date +%s) - s ))s $(date)" >> $LOG
else
  echo "CnMain $N FAIL $(( $(date +%s) - s ))s" >> $LOG; tail -30 /home/user/erdos883/agents/l8/out/cnmain_$N.out >> $LOG
fi
