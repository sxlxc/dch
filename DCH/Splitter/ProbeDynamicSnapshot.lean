module

public import DCH.Splitter.ProbeDynamicEnds
import Mathlib.Tactic

/-! A leaf stores a stable handle. A threshold query invokes the current geometric test on handles fetched from the digits and their binary subtrees. -/
@[expose] public section
noncomputable section
namespace DCH.OracleArray.ProbeTree.Junction
open Merger ProtectedSearch TreeSplitter
open scoped Classical

namespace Dynamic
variable {α : Type} {h : ℕ}

open Replay
variable {t : Tower α 0} {n : ℕ} {c : ProtectedColoring n} {test : α → Bool × Bool}

structure Realizes (t : Tower α 0) (test : α → Bool × Bool) (c : ProtectedColoring n) : Prop where
  size : (items t).length=n
  at_ : ∀i (h : i<(items t).length),test (items t)[i]=c.inspect (i+1)

def snapshot (t : Tower α 0) (n : ℕ) (test : α → Bool × Bool) (k : ℕ) : Bits × ℕ :=
  let red := clips t n (fun j => (test j).1) k
  let blue := clips t n (fun j => !(test j).2) k
  ((fun j => (red.1 j,!(blue.1 j))),red.2+blue.2)

theorem snapshot_spec (ok : Realizes t test c) (k : ℕ) :
    let z := snapshot t n test k
    Agrees n (radius k) c.inspect z.1 ∧ z.2≤50*k+168 := by
  let r := fun j => (test j).1
  let b := fun j => !(test j).2
  have red : Prefix r (items t) c.redEnd.val := by
    refine ⟨by rw [ok.size];exact Nat.le_of_lt_succ c.redEnd.isLt,?_⟩
    intro j _
    simp only [r,ok.at_,ProtectedColoring.inspect,decide_eq_true_eq]
    omega
  have blue : Prefix b (items t) c.beforeBlue.val := by
    refine ⟨by rw [ok.size];exact Nat.le_of_lt_succ c.beforeBlue.isLt,?_⟩
    intro j _
    simp only [b,ok.at_,ProtectedColoring.inspect,Bool.not_eq_true',decide_eq_false_iff_not]
    omega
  obtain ⟨hr,cr⟩ := clips_spec ok.size red k
  obtain ⟨hb,cb⟩ := clips_spec ok.size blue k
  refine ⟨?_,by change (clips t n r k).2+(clips t n b k).2≤_;omega⟩
  intro j near
  change c.inspect j=((clips t n r k).1 j,!(clips t n b k).1 j)
  apply Prod.ext
  · apply Bool.eq_iff_iff.mpr
    simpa [ProtectedColoring.inspect] using (hr j near).symm
  · apply Bool.eq_iff_iff.mpr
    simp only [ProtectedColoring.inspect,decide_eq_true_eq,Bool.not_eq_true',
      ←Bool.not_eq_true,hb j near,not_le]

end Dynamic

end DCH.OracleArray.ProbeTree.Junction
