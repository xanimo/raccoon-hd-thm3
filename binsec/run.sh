#!/bin/sh
# Binsec/Rel 0.11.3 (checkct) with bitwuzla on the three straight-line parts of sign.cpp.
# usage: BINSEC=/path/to/binsec [SET=tpow2] ./run.sh     (bitwuzla on PATH)
BINSEC=${BINSEC:-binsec}
mkdir -p bin logs
gcc -O2 -c ../ctgauss/ctgauss.c -o bin/ctgauss.o
check() { # $1 tag, $2 seg, $3 extra flags
  cfg=seg12.cfg; [ $2 = 3 ] && cfg=seg3.cfg
  r=$($BINSEC -sse -checkct -sse-script $cfg -smt-solver bitwuzla -sse-depth 1000000000 bin/$1 2>&1 | tee logs/$1.log)
  st=$(echo "$r" | grep -o 'Program status is : [a-z]*' | awk '{print $NF}')
  cf=$(echo "$r" | grep -o '[0-9]* / [0-9]* control flow checks pass')
  ma=$(echo "$r" | grep -o '[0-9]* / [0-9]* memory access checks pass')
  echo "$1 status=$st cf=[$cf] mem=[$ma]"
}
for cc in ${CCS:-g++ clang++}; do for opt in ${OPTS:-O1 O2 O3 Os}; do for seg in 1 2 3; do
  tag=$cc-$opt-seg$seg
  $cc -$opt -static -fno-builtin -DSEG=$seg -DRG_PARAMS="\"${SET:-pow2}/params.h\"" -I.. -o bin/$tag harness.cpp bin/ctgauss.o 2>/dev/null || { echo "$tag build failed"; continue; }
  check $tag $seg
done; done; done
g++ -O2 -static -fno-builtin -DSEG=1 -DLEAK -DRG_PARAMS="\"${SET:-pow2}/params.h\"" -I.. -o bin/control-leak harness.cpp bin/ctgauss.o
check control-leak 1
