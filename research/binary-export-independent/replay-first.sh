#!/usr/bin/env bash
set -euo pipefail
project_dir=/home/lazyinspirit/Projects/s3-young-boundary-recovery-lean
cd "$project_dir"
export LEAN_PATH="$project_dir/research/binary-export-independent/imports${LEAN_PATH:+:$LEAN_PATH}"
exec systemd-run --user --scope --quiet --slice=leanworkflow-fbf3fbaca44fd3f4.slice bash /home/lazyinspirit/Projects/workflow-engines/tools/lean-workflow/compile-with-slot.sh /run/user/1000/leanworkflow-fbf3fbaca44fd3f4.compile.lock timeout --kill-after=8s 180s /home/lazyinspirit/.elan/toolchains/leanprover--lean4---v4.36.0-rc2/bin/lake env lean -j1 research/binary-export-independent/FirstExact.lean
