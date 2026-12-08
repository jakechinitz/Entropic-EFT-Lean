#!/bin/bash
cd /home/claude/gaia300
for t in nss_two_body_orbit nss_acceleration_astro nss_non_linear_spectro nss_multiple_orbits nss_vim_fl rvs_two_body_orbit vari_eclipsing_binary rv_combined_orbital_solutions; do
  python3 pixfetch.py data/flagshell $t 0 3 "SELECT DISTINCT source_id FROM gaiadr4.$t" > data/flagshell/$t.out 2>&1
done
python3 pixfetch.py data/flagshell resolved_pair 0 3 "SELECT source_id, source_id_secondary, separation, solution_type FROM gaiadr4.nss_resolved_pair WHERE parallax > 3.2 AND parallax <= 5" > data/flagshell/resolved_pair.out 2>&1
echo FLAGSDONE > data/flagshell/done.txt
