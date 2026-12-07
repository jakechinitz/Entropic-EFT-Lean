#!/bin/bash
cd /home/claude/gaia
for t in nss_two_body_orbit nss_acceleration_astro nss_non_linear_spectro nss_multiple_orbits nss_vim_fl rvs_two_body_orbit nss_multiplicity vari_eclipsing_binary rv_combined_orbital_solutions; do
  python3 tapjob.py data/flag4_$t.csv "SELECT DISTINCT n.source_id FROM gaiadr4.$t AS n JOIN gaiadr4.gaia_source AS g ON n.source_id = g.source_id WHERE g.parallax > 5 AND g.phot_g_mean_mag < 17" > data/flag4_$t.log 2>&1
done
python3 tapjob.py data/flag4_resolved_pair.csv "SELECT n.source_id, n.source_id_secondary, n.separation, n.solution_type FROM gaiadr4.nss_resolved_pair AS n WHERE n.parallax > 5" > data/flag4_resolved_pair.log 2>&1
for t in nss_two_body_orbit nss_acceleration_astro nss_non_linear_spectro; do
  python3 tapjob.py data/flag3_$t.csv "SELECT DISTINCT n.source_id FROM gaiadr3.$t AS n JOIN gaiadr3.gaia_source AS g ON n.source_id = g.source_id WHERE g.parallax > 5 AND g.phot_g_mean_mag < 17" > data/flag3_$t.log 2>&1
done
echo done > data/flags.done
