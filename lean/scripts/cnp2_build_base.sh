#!/bin/bash
# L13: generate and kernel-check a chunked mode-P base: cnp2_build_base.sh H [CH] [GF]
# one lean process at a time (nice 10, RSS cap 2900 MB), logs per-file time/peak to agents/l13/base_log.txt
cd /home/user/erdos883/lean
H=$1; CH=${2:-1000}; GF=${3:-8}; M=$(printf "B%05d" $H)
LOG=/home/user/erdos883/agents/l13/base_log.txt
scripts/cnp2_gen base $H Erdos883/CnP2Certs $M $CH $GF > /tmp/claude-0/cnp2_gen_$M.txt || exit 1
cat /tmp/claude-0/cnp2_gen_$M.txt >> $LOG
files="Erdos883/CnP2Certs/${M}D.lean $(ls Erdos883/CnP2Certs/${M}C*.lean | sort -V) Erdos883/CnP2Certs/$M.lean"
T0=$(date +%s)
for f in $files; do
  r=$(scripts/cnp2_mk.sh $f 2900 | head -3 | tr '\n' ' ')
  echo "$(basename $f) $(stat -c %s $f)B $r" >> $LOG
  case "$r" in rc=0*) ;; *) echo "FAILED $f: $r" >> $LOG; exit 1;; esac
done
echo "$M total wall $(( $(date +%s) - T0 ))s" >> $LOG
