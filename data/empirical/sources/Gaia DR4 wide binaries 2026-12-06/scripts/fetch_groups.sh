#!/bin/bash
cd /home/claude/gaia
for g in "$@"; do
  python3 chunkfetch.py data/g4/$g cols/$g.txt "phot_g_mean_mag < 17 AND parallax_over_error > 20" gaiadr4.gaia_source "5,6.3,8.4,1000" 1 > data/g4/$g.out 2>&1
done
