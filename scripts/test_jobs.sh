# SPDX-License-Identifier: MIT
# Parallel test cases for scripts/test_rjtv.sh and scripts/test_regress.sh (sourced, not run).
#
# A job is one function call that runs in the background: its output goes to its own file and
# its failure count (the variable `fails` of the job) to another file. `job_join` waits for every
# job, prints the outputs in the order in which the jobs started, and adds the failure counts to
# `fails`. A case that reads the output of an earlier case is in the same job as that case.
#
# RJTV_TEST_JOBS: the number of jobs that run at the same time. The default is
# min(nproc / 2, RJTV_MEM_GB / 7): a proof uses about one core and 6 GB. RJTV_MEM_GB is the
# memory that the tests may use (default 35).
# Needs: $tmp (a directory), fails (a number).

test_mem_gb=${RJTV_MEM_GB:-35}
test_jobs=${RJTV_TEST_JOBS:-}
if [ -z "$test_jobs" ]; then
  test_jobs=$(( $(nproc) / 2 ))
  (( test_mem_gb / 7 < test_jobs )) && test_jobs=$(( test_mem_gb / 7 ))
fi
(( test_jobs >= 1 )) || test_jobs=1
job_names=()
job_seq=0

# job <name> <function> [args...]: run `<function> args...` as a job.
job() {
  local name="$1"
  shift
  while [ "$(jobs -rp | wc -l)" -ge "$test_jobs" ]; do wait -n; done
  job_seq=$((job_seq + 1))
  local id
  id="$(printf '%04d' "$job_seq")_$name"
  job_names+=("$id")
  (
    fails=0
    "$@" >"$tmp/job_$id.out" 2>&1
    echo "$fails" >"$tmp/job_$id.fails"
  ) &
}

# job_join: wait for every job; print the outputs in the start order; add the failures.
job_join() {
  wait
  local id f
  for id in ${job_names[@]+"${job_names[@]}"}; do
    cat "$tmp/job_$id.out"
    if [ -f "$tmp/job_$id.fails" ]; then
      f="$(cat "$tmp/job_$id.fails")"
    else
      echo "FAIL ${id#*_}: the job did not finish"
      f=1
    fi
    fails=$((fails + f))
  done
  job_names=()
}
