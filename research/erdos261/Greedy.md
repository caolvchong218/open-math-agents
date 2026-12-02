# Erdős 261(ii), finite verification

The greedy representation terminates for every start from 1 to 100,000,000. This is an exact C++ computation without a Lean certificate. No result beyond that range is asserted. Coalescence has prior uses, including PALOMAR-2026-10-11-000016. AI-assisted work, no priority claim.

Compile sorted.cpp using g++ -O3 -march=native -std=c++17 and run with arguments 100000000 2000000000. See sorted.txt. A hash-based version long.cpp checked the first ten million separately. Both runs end by index 1449322158.

Start at n >= 2 with residual n in units of 2^(-n). At each later index m double the residual, then subtract m if possible, selecting m/2^m precisely in this case. Thus zero guarantees exact equality, and all selected terms are distinct and strictly smaller than the target, so there are at least two. Use the same representation for 1 as for 2. After each step the residual is at most m, by induction. Equal residuals at the same index have identical future evolution. The computation inserts each start after that index's update and periodically removes duplicates and absorbing zeros. Signed 32-bit arithmetic suffices through index 10^9 and the terminal loops use 64 bits.
