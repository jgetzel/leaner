#!/usr/bin/env bash
. "$(dirname "$0")/../Harness/memcap.sh"
set -e
awk 'BEGIN { s = "x"; for (i = 0; i < 30; i++) s = s s }'
