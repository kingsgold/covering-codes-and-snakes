#!/bin/bash
set -euo pipefail
sed -e '/^bool pack(/i #include "tails.hpp"' \
-e '/^[ ]*if(k>=15)show/a\        if(k==15){for(auto \&v:front)if(tail::attempt(v,16))return true;cout<<"tested "<<tail::tests<<" branches "<<tail::children<<endl;return false;}' \
-e 's/read();gen.seed/read();tail::init();gen.seed/' packing.cpp > scratch/tails.cpp
g++ -std=c++20 -O3 -march=native -I. scratch/tails.cpp -o bin/tails
bin/tails 2514 3100 9 10 8
