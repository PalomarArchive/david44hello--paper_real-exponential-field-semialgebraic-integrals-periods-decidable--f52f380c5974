#!/usr/bin/env bash
# Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
set -euo pipefail
cd "$(dirname "$0")/.."
sha256sum -c FROZEN_STATEMENTS_SHA256SUMS
if grep -rnE '\b(sorry|admit|native_decide|unsafe|implemented_by|extern|csimp|axiom|debug.skipKernelTC)\b' \
  RealPeriodDecidability.lean RealPeriodDecidability RegistrySolution.lean PrintAxioms.lean Audit.lean
then
  echo 'Unexpected construct in the solution or a probe.' >&2
  exit 1
else
  status=$?
  if ((status != 1)); then exit "$status"; fi
fi
test "$(grep -c '^  sorry$' RegistryChallenge.lean)" = 1
test "$(grep -ow 'sorry' RegistryChallenge.lean | wc -l)" = 1
lake env lean --version
lake build
lake build RegistryChallenge RegistrySolution
python3 scripts/audit.py
