module

public import DCH.Merger.Machine.ReplaceSymbolicOnline
import Mathlib.Tactic

/-! Cost of the extra work on each invocation of the underlying bordered merger. The two input lists may have changed priority tags within the same set of public coordinates. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace.Direct.Symbolic.Augment
open Filter
open Specialized (Setting)
open PaperReplace.Extended (Domain)
open scoped Classical

abbrev Fee (s : Setting) :=
  Bordered.State s.inner → Bool → ℕ → List Point → CallResult (Bordered.State s.inner) → ℕ → Prop

def Prices (s : Setting) (A : Finset Point) (charged : Fee s)
    (extra : Bordered.State s.inner → ℕ) (rate : ℕ) : Prop :=
  ∀ (I Y : Inputs) (H K : Finset Point) (d : Bool) (p : Point) (L : List Point)
    (w : Bordered.State s.inner) (loc : LocatorTable) (raw : CallResult (Bordered.State s.inner)),
    let U := s.code.paint H (s.outer.pad I)
    let B := s.code.paint K (s.outer.pad Y)
    I.points⊆A → Y.points⊆A → U.replace d p L=B → p∉L → LegalReplace U d p L →
      Domain s.code.domain U → Domain s.code.domain B → Bordered.rep w U loc →
      (Bordered.ops s.inner).replace w d (loc.locate p) L raw →
      (∃k,charged w d (loc.locate p) L raw k) ∧ ∀k,charged w d (loc.locate p) L raw k →
        k + extra raw.state ≤ extra w + rate*(1+L.length)

structure Meter where
  rate : ℕ
  extra : ∀s : Setting, Bordered.State s.inner → ℕ
  charged : ∀s : Setting, Fee s
  calls : ∀A : Finset Point, ∀ᶠ s in (Online.scale.filter : Filter Setting),
    Prices s A (charged s) (extra s) rate

end DCH.Merger.Physical.PaperReplace.Direct.Symbolic.Augment
