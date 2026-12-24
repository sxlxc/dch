module

public import DCH.Merger.Machine.ReplaceSymbolicOnline
import Mathlib.Tactic

/-! Combine an additional measured part of Replace with the public merger. Each charge is for the same concrete input manager, operation, and returned manager. A finite domain may have to be enlarged for the comparison proofs. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace.Direct.Symbolic.Uniform
open Filter
open Specialized (Setting)
open scoped Classical

local notation "arena_" => (Ultrafilter.toFilter (Scale.filter Online.scale))

structure Meter where
  rate : ℕ
  extra : ∀s : Setting, Concrete s → ℕ
  added : ∀s : Setting, Concrete s → Bool → ℕ → List Point → CallResult (Concrete s) → ℕ → Prop
  cap : ∀s v, extra s v ≤ rate*v.size
  calls : ∀ (I : Inputs) d p L, I.Legal → LegalReplace I d p L →
    ∀ᶠ s in arena_, ∀ (v : Concrete s) (name : Point → ℕ) (ans : CallResult (Concrete s)),
      I.points⊆s.domain → (I.replace d p L).points⊆s.domain → Specialized.rep s v I name →
      (Specialized.ops s).replace v d (name p) L ans →
      (∃k, added s v d (name p) L ans k) ∧ ∀k, added s v d (name p) L ans k →
        k + extra s ans.state ≤ extra s v + rate*(1+L.length+ans.output.length)

end DCH.Merger.Physical.PaperReplace.Direct.Symbolic.Uniform
