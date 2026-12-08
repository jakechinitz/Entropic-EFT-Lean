#!/bin/bash
cd /home/claude/gaia300
run(){ python3 analyze.py pairs_dr4.pkl dr4_300pc_$1 plan.json --set "$2" > o_dr4_300pc_$1.txt 2>&1; }
run wide_only '{"s_bins_au":[2500,4000,6500,10000,17000,30000]}' &
run all_masses '{"M_min":0.5,"M_max":3.0}' &
wait
run psep_1.3 '{"p_sep":1.3}' &
run psep_1.9 '{"p_sep":1.9}' &
wait
run low_noise '{"sigtil_max":0.05}' &
run near_150pc '{"d_max":150}' &
wait
run no_rv_requirement '{"require_rv":false}' &
run vtil_lt_2 '{"vtil_fit_max":2.0,"n_vbins":20}' &
wait
echo done > variants300.done
