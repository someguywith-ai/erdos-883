#!/bin/bash
cd /home/user/erdos883/agents/o4
for n in $(cat out/sample_list.txt); do ./mono $n $n 1 0 out/sample.txt 0; done
