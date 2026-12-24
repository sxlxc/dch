module

public import DCH.Merger.TiePort
import Mathlib.Tactic

/-! Update one public cell on an ownership change or reclaim it if the coordinate disappears. The remaining cells need no writes. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Tie
open Filter Perturb
open scoped Topology Classical

namespace Book

open Cslib.Algorithms.Lean
variable {w : Book} {name refs next : Point → ℕ} {U V : Set Point} {p q : Point}
  {i j : ℕ} {xs : List Point}

theorem Issued.redirect (a : Issued w U name refs) (m : p∈U)
    (kept : ∀q∈U,q≠p → next q=refs q) :
    Issued (w.redirect (name p) p (next p)) U name next := by
  refine ⟨?_,a.allocated,?_⟩
  · intro q mq
    by_cases same : q=p
    · subst q;simp [Book.redirect]
    have ne : name q≠name p := fun e => same (a.inj mq m e)
    simp only [Book.redirect,Function.update_of_ne ne,a.get q mq,kept q mq same]
  · intro i z hit
    by_cases eq : i=name p
    · simp only [Book.redirect,eq,Function.update_self,Option.some.injEq] at hit
      subst z;exact ⟨m,eq⟩
    simp only [Book.redirect,Function.update_of_ne eq] at hit
    exact a.live i z hit

theorem Issued.erase (a : Issued w U name refs) (m : p∈U)
    (kept : ∀q∈U,q≠p → next q=refs q) :
    Issued (w.erase (name p)) (U\{p}) name next := by
  refine ⟨?_,fun q mq => a.allocated q mq.1,?_⟩
  · rintro q ⟨mq,nq⟩
    have ne : name q≠name p := fun e => nq (a.inj mq m e)
    simp only [Book.erase,Function.update_of_ne ne,a.get q mq,kept q mq nq]
  · intro i z hit
    by_cases eq : i=name p
    · simp only [Book.erase,eq,Function.update_self] at hit;contradiction
    simp only [Book.erase,Function.update_of_ne eq] at hit
    obtain ⟨mem,e⟩ := a.live i z hit
    exact ⟨⟨mem,fun same => eq (e.trans (congrArg name same))⟩,e⟩

theorem Issued.lookup (a : Issued w U name refs) (i : ℕ) :
    w.read i=some p ↔ p∈U ∧ i=name p := by
  constructor
  · intro m
    obtain ⟨z,e,rfl⟩ := Option.map_eq_some_iff.mp m
    exact a.live i z e
  · rintro ⟨m,rfl⟩;exact a.read m

end Book

end DCH.Merger.Tie
