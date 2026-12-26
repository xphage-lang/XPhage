import Lake
open Lake DSL

/- XPhage formal core: layer modules under `XPhageCore/`,
   root module `XPhageCore.lean` re-exports them all.
   Build with `lake build` (toolchain pinned in
   `lean-toolchain`).  No Mathlib, no `sorry`. -/
package «xphage-formal» where

@[default_target]
lean_lib XPhageCore where
