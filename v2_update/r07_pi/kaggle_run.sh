#!/usr/bin/env bash
# Only the existing cold-a kernel may receive new private versions.
set -euo pipefail
export PATH="$HOME/.cargo/bin:$HOME/.elan/bin:$HOME/.local/bin:$PATH" PYTHONDONTWRITEBYTECODE=1
cd "$(dirname "$0")"
job=$1; tag=$2; device=$3; seconds=$4
[[ "$device" == cpu ]] || { echo 'Kaggle CPU only' >&2; exit 2; }
[[ "$job" =~ ^[a-z0-9-]+$ && "$tag" =~ ^[a-z0-9-]+$ ]]
[[ ! -e "kaggle/$tag" && ! -e "jobs/kg_$tag.py" ]]
# The lock is local to this track; never upload the working directory.
exec 9>>kaggle/dispatch.lock
flock -n 9
read -r slug <../r06_pi/kaggle/cold-a/slug.txt
[[ $slug == cs06pi-cold-a-261227192457 ]]
mkdir -p "kaggle/$tag"
printf '%s\n' "$slug" >"kaggle/$tag/slug.txt"
env OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 MKL_NUM_THREADS=1 nice -n 10 prlimit --as=3221225472 -- python3 -B kaggle_pack.py "$job" "$tag"
for backoff in 0 90 180 300; do
    # Every version and every retry shares the same eight-minute floor.
    # For pre-clock launches use the newest trace mtime conservatively.
    last=0
    if [[ -e kaggle/last_push ]]; then
        read -r last <kaggle/last_push
        [[ $last =~ ^[0-9]+$ ]]
    else
        for old in kaggle/*/cli-*.txt; do
            [[ -f "$old" ]] || continue
            stamp=$(stat -c %Y "$old")
            if ((stamp>last)); then last=$stamp; fi
        done
    fi
    floor=$((last + 480 - $(date +%s)))
    wait_for=$((floor > backoff ? floor : backoff))
    jitter=$((30 + RANDOM % 61))
    printf 'Kaggle admission: backoff=%s minimum_wait=%s jitter=%s\n' "$backoff" "$wait_for" "$jitter"
    sleep "$((wait_for+jitter))"
    trace="kaggle/$tag/cli-$backoff.txt"
    date +%s >kaggle/last_push
    if kaggle-wrap run --accelerator "$device" --no-internet --slug "$slug" --wait --poll-interval 40 --timeout "$seconds" --output-dir "kaggle/$tag/out" "jobs/kg_$tag.py" >"$trace" 2>&1; then
        cp "$trace" "kaggle/$tag/cli.txt"
        break
    fi
    if ! grep -Eq '429 .*SaveKernel' "$trace" || [[ $backoff -eq 300 ]]; then
        cp "$trace" "kaggle/$tag/cli.txt"
        exit 1
    fi
done
result="kaggle/$tag/out/result.txt"
grep -Fx 'CLOUD_JOB_OK' "$result"
grep -Fx 'RUN_COMPLETE' "$result"
grep -E '^(COLD |CLOUD_SECONDS|[A-Z]+_DONE)' "$result"
