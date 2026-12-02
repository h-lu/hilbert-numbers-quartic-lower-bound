#!/usr/bin/env bash
# Rebuild the pinned proof packages and check the paper-shaped statement.
set -euo pipefail
cd "$(dirname "$0")/companion"
bash prepare.sh
lake exe cache get Mathlib
lake build
lake env lean -DwarningAsError=true TrustAudit.lean
lake env lean -DwarningAsError=true PaperStatementAudit.lean
lake env leanchecker --verbose PaperMain
lake env leanchecker --verbose FiniteAppendix
