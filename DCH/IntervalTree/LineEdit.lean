module

public import DCH.IntervalTree.CleanCredit
public import DCH.IntervalTree.ExtentTable
public import DCH.IntervalTree.SpanTest
import Mathlib.Tactic

/-! One physical line edit after its chunk has been located. A hidden
line stays in its old secondary. A visible line is reinserted precisely
when it is absent or its old node cannot cover the new activity arc. -/

@[expose] public section
noncomputable section
namespace DCH.IntervalTree.BucketMemory
open Parametric Cslib.Algorithms.Lean BTree.Addressed Sentinels Finset
open scoped Classical
variable {H : Type} {D : ℕ → ℕ}

structure Placement where
  node : ℕ
  lo : EReal
  hi : EReal

def final (m : Extents) (old : Option ℕ) : Option Placement → Option ℕ
  | none => old
  | some dest => match old with
    | none => some dest.node
    | some u => if fits (m u) dest.lo dest.hi then some u else some dest.node

def forced (m : Extents) (old : Option ℕ) (dest : Option Placement) := ∃ u z, old=some u ∧ dest=some z ∧ ¬fits (m u) z.lo z.hi

def adjust (hp : VerticalHeap H D) (point : ℕ → Point) (m : Extents) (s : State H) (i : ℕ) : Option Placement → TimeM ℕ (State H)
  | none => ⟨s,1⟩
  | some z => match s.links.actual.owner i with
    | none => let p := place hp point s i (some z.node); ⟨p.ret,p.time+2⟩
    | some u =>
      if fits (m u) z.lo z.hi then ⟨s,5⟩
      else
        let removed := erase hp point s i
        let p := place hp point removed.ret i (some z.node)
        ⟨p.ret,removed.time+p.time+5⟩

def revise (hp : VerticalHeap H D) (point : ℕ → Point) (m : Extents) (s : State H) (i : ℕ) (dest : Option Placement) :=
  let a := adjust hp point m s i dest
  let c := editHome a.ret i (dest.map Placement.node)
  (⟨c.ret,a.time+c.time+2⟩ : TimeM ℕ (State H))

private theorem update_eq (f : ℕ → Option ℕ) (i : ℕ) : Function.update f i (f i)=f := by
  ext j; by_cases eq : j=i <;> simp [eq]

theorem adjust_ok (hp : VerticalHeap H D) (point : ℕ → Point) (m : Extents) (s : State H) (vs : Valid hp point s)
    (disj : Distinct point s) (i : ℕ) (dest : Option Placement) :
    let z := adjust hp point m s i dest
    Valid hp point z.ret ∧ z.ret.links.canonical=s.links.canonical ∧
      z.ret.links.actual.owner=Function.update s.links.actual.owner i (final m (s.links.actual.owner i) dest) := by
  cases dest with
  | none => exact ⟨vs,rfl,(update_eq ..).symm⟩
  | some dest =>
    cases atU : s.links.actual.owner i with
    | none =>
      have ⟨v,canon,own,_⟩ := place_ok hp point s vs i atU (some dest.node)
      exact ⟨by simpa [adjust,atU] using v,by simpa [adjust,atU] using canon,by simpa [adjust,atU,final] using own⟩
    | some u =>
      by_cases adequate : fits (m u) dest.lo dest.hi
      · exact ⟨by simpa [adjust,atU,adequate] using vs,by simp [adjust,atU,adequate],
          by simp [adjust,atU,adequate,final]⟩
      · obtain ⟨valid,_,same,cleared,_⟩ := erase_ok hp point s vs disj i
        have vacated : (erase hp point s i).ret.links.actual.owner i=none := by rw [cleared,Function.update_self]
        have ⟨v,canon,own,_⟩ := place_ok hp point _ valid i vacated (some dest.node)
        refine ⟨by simpa [adjust,atU,adequate] using v,by simpa [adjust,atU,adequate] using canon.trans same,?_⟩
        simp [adjust,atU,adequate,final,own,cleared]

theorem revise_ok (hp : VerticalHeap H D) (point : ℕ → Point) (m : Extents) (s : State H) (vs : Valid hp point s)
    (disj : Distinct point s) (i : ℕ) (unique : ∀ j, s.links.actual.owner j≠none → point j=point i → j=i)
    (dest : Option Placement) :
    let out := (revise hp point m s i dest).ret
    Valid hp point out ∧ Distinct point out ∧
      out.links.canonical.owner=Function.update s.links.canonical.owner i (dest.map Placement.node) ∧
      out.links.actual.owner=Function.update s.links.actual.owner i (final m (s.links.actual.owner i) dest) := by
  obtain ⟨new,homes,actual⟩ := adjust_ok hp point m s vs disj i dest
  obtain ⟨valid,kept,canon,_,_⟩ := editHome_ok hp point _ new i (dest.map Placement.node)
  rw [homes] at canon
  have act := (congrArg Incidence.Fields.owner kept).trans actual
  refine ⟨valid,?_,canon,act⟩
  intro a b va vb eq
  change (editHome _ _ _).ret.links.actual.owner a≠none at va
  change (editHome _ _ _).ret.links.actual.owner b≠none at vb
  rw [act] at va vb
  by_cases hit : a=i
  · subst a; by_cases other : b=i
    · exact other.symm
    · rw [Function.update_of_ne other] at vb; exact (unique b vb eq.symm).symm
  · rw [Function.update_of_ne hit] at va
    by_cases other : b=i
    · subst b; exact unique a va eq
    · rw [Function.update_of_ne other] at vb; exact disj _ _ va vb eq

theorem placement_fits (m : Extents) (old : Option ℕ) (dest : Placement) (cover : fits (m dest.node) dest.lo dest.hi) :
    ∃ u, final m old (some dest)=some u ∧ fits (m u) dest.lo dest.hi := by
  cases old with
  | none => exact ⟨_,rfl,cover⟩
  | some u =>
    by_cases ready : fits (m u) dest.lo dest.hi <;> simp_all [final]

end DCH.IntervalTree.BucketMemory
