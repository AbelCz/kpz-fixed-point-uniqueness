#!/bin/sh
set -eu
cd "$(dirname "$0")"
kpz_lake=${KPZ449_LAKE:-lake}
kpz_log=$(mktemp)
trap 'rm -f "$kpz_log"' EXIT HUP INT TERM

"$kpz_lake" env lean --version
if grep -En '(^|[^A-Za-z0-9_])(sorry|admit|sorryAx|axiom|unsafe)([^A-Za-z0-9_]|$)' KPZ449.lean; then
    printf '%s\n' 'Unexpected proof hole, axiom declaration, or unsafe declaration.' >&2
    exit 1
fi
"$kpz_lake" build
"$kpz_lake" env lean --trust=0 -DwarningAsError=true KPZ449.lean > "$kpz_log"
cat "$kpz_log"

for kpz_theorem in flow_admissible distinct_laws published_remark_4_12_nonunique published_remark_4_12_disproved; do
    grep -Fx "'KPZ449.$kpz_theorem' depends on axioms: [propext, Classical.choice, Quot.sound]" "$kpz_log" > /dev/null
done
printf '%s\n' 'PASS: four declarations rechecked at trust level zero with only standard axioms.'
