#!/bin/bash
cd /home/claude/gaia
python3 chunkfetch.py data/f3/f cols/f3.txt "phot_g_mean_mag >= 17 AND parallax_over_error > 5" gaiadr3.gaia_source "4.7,5.5,6.5,8,11,1000" 1 > data/f3/f.out 2>&1
while [ $(grep -c ALLDONE data/g4/g*.log | awk -F: '{s+=$2} END {print s}') -lt 8 ]; do sleep 10; done
python3 chunkfetch.py data/f4/fa cols/f4a.txt "phot_g_mean_mag >= 17 AND parallax_over_error > 5" gaiadr4.gaia_source "4.7,5.5,6.5,8,11,1000" 2 > data/f4/fa.out 2>&1 &
python3 chunkfetch.py data/f4/fb cols/f4b.txt "phot_g_mean_mag >= 17 AND parallax_over_error > 5" gaiadr4.gaia_source "4.7,5.5,6.5,8,11,1000" 2 > data/f4/fb.out 2>&1 &
wait
