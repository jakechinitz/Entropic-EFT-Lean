#!/bin/bash
# usage: get.sh name ra dec radius_deg
cd /home/claude/dw
W="CONTAINS(POINT('ICRS', ra, dec), CIRCLE('ICRS', $2, $3, $4))=1 AND phot_g_mean_mag < 20.3 AND parallax < 0.6 AND parallax > -0.6 AND pmra > -2.5 AND pmra < 2.5 AND pmdec > -2.5 AND pmdec < 2.5 AND bp_rp > 0.5 AND bp_rp < 1.7"
python3 tapjob.py $1_a.csv "SELECT source_id, ra, dec, parallax, parallax_error, pmra, pmdec FROM gaiadr4.gaia_source WHERE $W" > $1_a.log 2>&1 &
python3 tapjob.py $1_b.csv "SELECT source_id, pmra_error, pmdec_error, pmra_pmdec_corr, phot_g_mean_mag, bp_rp, ruwe FROM gaiadr4.gaia_source WHERE $W" > $1_b.log 2>&1 &
python3 tapjob.py $1_3.csv "SELECT source_id, ra, dec, parallax, parallax_error, pmra, pmdec, pmra_error, pmdec_error, pmra_pmdec_corr, phot_g_mean_mag, bp_rp, ruwe FROM gaiadr3.gaia_source WHERE $W" > $1_3.log 2>&1 &
wait
