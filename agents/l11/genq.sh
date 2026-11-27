#!/bin/bash
# genq.sh klo khi : mode-P interval certificates [6k-1,6k+1] (L12's cn4_gen on L13's base B03001, or own 300-wide bases BX<H> above 3001)
# into Erdos883/CnCertsX/Q<6k-1>.lean, namespace Erdos883.CnX.Q..., kernel checks one at a time.
cd /home/user/erdos883/lean
A=/home/user/erdos883/agents/l11; LIMV=${LIM:-3000}
for k in $(seq $1 $2); do nL=$((6*k-1)); nH=$((6*k+1)); M=$(printf "Q%04d" $nL)
  if [ $nH -le 3001 ]; then B=B03001; BW=3; BW2=6
  else # own base for the 300-wide plateau (H-300, H] (L13's cnp2_gen), as Erdos883/CnCertsX/BX<H>*
    H=$(( 3001 + 300 * ( (nH - 3001 + 299) / 300 ) )); B=$(printf "BX%05d" $H); BL=$(printf "B%05d" $H)
    if [ ! -f Erdos883/CnCertsX/$B.lean ]; then
      T=$(mktemp -d); info=$(nice -n 10 scripts/cnp2_gen base $H $T $BL 1000 8) || { echo "BASE GEN FAIL $H" >> $A/genq_log.txt; exit 1; }
      echo "$info" >> $A/genq_log.txt
      for f in $T/$BL*.lean; do sf=$(basename $f | sed "s/^$BL/$B/")
        sed -e "s/Erdos883\.CnP2Certs\.$BL/Erdos883.CnCertsX.$B/g" -e "s/Erdos883\.CnP2\.$BL\b/Erdos883.CnX.$B/g" \
            -e "s/(agent L13)/(agent L13's generator, run by agent L11)/" $f > Erdos883/CnCertsX/$sf; done
      rm -rf $T; python3 $A/mkqfile.py $H $A/q4/$B.q > /dev/null
      echo "$info" | grep -o "W=[0-9]* W2=[0-9]*" > $A/q4/$B.w
    fi
    BW=$(sed 's/W=\([0-9]*\) W2=\([0-9]*\)/\1/' $A/q4/$B.w); BW2=$(sed 's/W=\([0-9]*\) W2=\([0-9]*\)/\2/' $A/q4/$B.w)
  fi
  out=$(LIM=$LIMV QFILE=$A/q4/$B.q BW=$BW BW2=$BW2 BASE=$B nice -n 10 scripts/cn4_gen $nL $nH $A/q4 $M)
  echo "$out" | head -1 >> $A/genq_log.txt
  echo "$out" | grep -q " PASS " || { echo "GEN FAIL $nL" >> $A/genq_log.txt; exit 1; }
  sed -e "s/^import Erdos883.CnP2Certs.BX/import Erdos883.CnCertsX.BX/" -e "s/^namespace Erdos883.CnP4.$M\$/set_option Elab.async false\n\nnamespace Erdos883.CnX.$M/" \
      -e "s/^end Erdos883.CnP4.$M\$/end Erdos883.CnX.$M/" \
      -e "s/^open Erdos883.Cn Erdos883.CnP Erdos883.CnP2\$/open Erdos883.Cn Erdos883.CnP Erdos883.CnP2 Erdos883.CnP4/" \
      -e "s/(m-ranges + family C, agent L12)/(m-ranges + family C, agent L12; run by agent L11)/" \
      $A/q4/$M.lean > Erdos883/CnCertsX/$M.lean
  grep -q "^namespace Erdos883.CnX.$M" Erdos883/CnCertsX/$M.lean && grep -q "^end Erdos883.CnX.$M" Erdos883/CnCertsX/$M.lean || { echo "SED FAIL $M" >> $A/genq_log.txt; exit 1; }
  rm $A/q4/$M.lean
done
