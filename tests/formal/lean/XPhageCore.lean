/-
XPhage formal core — mechanized subset (Lean 4, no Mathlib).

The proof is split into layer modules under `XPhageCore/`
(Core, Ownership, Backend, BackendAbi, Semantics, Frontend,
Parser, Optimisation, Diagnostics, Algo, Linkage, AlgoPaths,
AlgoMore, ParserExt, BackendControl, BackendHeap,
BackendClosureFfi, BackendCurry, ParserDecl,
ParserStmt, BackendNestedHeap, BackendEmitterLink,
AnalyserJoin, AnalyserLoan,
AnalyserPlaceholder, AnalyserScope,
AnalyserSummary, AnalyserLambda,
AnalyserSendSync, Finally, AnalyserFfi),
each importing the previous layer.
Declaration names are unchanged from the single-file form.
Scope, honestly: a mechanized proof for the modelled
fragment only — not the whole language, not the compiler,
not Rust-level safety.  No `sorry`; check with
`lake build` in `tests/formal/lean`.
-/

import XPhageCore.Core
import XPhageCore.Ownership
import XPhageCore.Backend
import XPhageCore.BackendAbi
import XPhageCore.Semantics
import XPhageCore.Frontend
import XPhageCore.Parser
import XPhageCore.Optimisation
import XPhageCore.Diagnostics
import XPhageCore.Algo
import XPhageCore.Linkage
import XPhageCore.AlgoPaths
import XPhageCore.AlgoMore
import XPhageCore.ParserExt
import XPhageCore.BackendControl
import XPhageCore.BackendHeap
import XPhageCore.BackendNestedHeap
import XPhageCore.BackendClosureFfi
import XPhageCore.BackendCurry
import XPhageCore.ParserDecl
import XPhageCore.ParserStmt
import XPhageCore.BackendEmitterLink
import XPhageCore.AnalyserJoin
import XPhageCore.AnalyserLoan
import XPhageCore.AnalyserPlaceholder
import XPhageCore.AnalyserScope
import XPhageCore.AnalyserSummary
import XPhageCore.AnalyserLambda
import XPhageCore.AnalyserSendSync
import XPhageCore.Finally
import XPhageCore.AnalyserFfi
