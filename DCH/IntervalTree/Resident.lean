module

public import DCH.Incremental.Base
public import DCH.IntervalTree.EpochWork
import Mathlib.Tactic

/-! Resident secondary heaps for the interval-tree descents. At each
bucket the machine calls the stored heap directly. Different occurrences
may contain distinct heap states representing the same mathematical set. -/

@[expose] public section
noncomputable section
namespace DCH.IntervalTree
open Cslib.Algorithms.Lean Envelope Parametric Set
open scoped Classical

inductive Resident (H : Type)
  | stop
  | slot (heap : H) (next : Resident H)
  | cut (key : ℝ) (left right : Resident H)

namespace Resident
variable {H : Type} {D : ℕ → ℕ}

inductive Rep (hp : VerticalHeap H D) (cap : ℕ) : Resident H → Index → Prop
  | stop : Rep hp cap .stop .stop
  | slot {h B n s t} (localRep : hp.rep h B n) (small : n ≤ cap) (next : Rep hp cap s t) :
      Rep hp cap (.slot h s) (.bucket B t)
  | cut (k : ℝ) {l l' r r'} (left : Rep hp cap l l') (right : Rep hp cap r r') :
      Rep hp cap (.cut k l r) (.cut k l' r')

def vertical (f : H → ℝ → TimeM ℕ (Option Point)) (x : ℝ) : Resident H → TimeM ℕ (Option Point)
  | .stop => ⟨none,1⟩
  | .slot h s =>
    let a := f h x
    let b := vertical f x s
    ⟨lower x a.ret b.ret,a.time+b.time+1⟩
  | .cut k l r =>
    let a := if x < k then vertical f x l else vertical f x r
    ⟨a.ret,1+a.time⟩

def contact (f : H → Point → TimeM ℕ (Option Point)) (q : Point) (a : Option Point) :
    Resident H → TimeM ℕ (Option Point)
  | .stop => ⟨a,1⟩
  | .slot h s =>
    let n := f h q
    let b := contact f q (choose q a n.ret) s
    ⟨b.ret,n.time+1+b.time⟩
  | .cut k l r =>
    let b := if value q a < ↑k then contact f q a l else contact f q a r
    ⟨b.ret,1+b.time⟩

theorem vertical_path {hp : VerticalHeap H D} {cap s t} (rep : Rep hp cap s t) (x : ℝ) :
    VerticalAnswer (t.path x) x (s.vertical hp.vertical x).ret ∧
      (s.vertical hp.vertical x).time ≤ t.queryBudget (hp.factor*logBudget cap) := by
  induction rep with
  | stop => exact ⟨rfl,le_rfl⟩
  | slot hr cap _ ih =>
    have loc := hp.vertical_ok hr x
    have rate := Nat.mul_le_mul_left hp.factor (Rebuild.logBudget_mono cap)
    refine ⟨lower_valid loc.1 ih.1,?_⟩
    simp only [vertical,Index.queryBudget]
    omega
  | cut k _ _ il ir =>
    by_cases cmp : x < k <;> simp only [vertical,Index.path,Index.queryBudget,cmp,ite_true,ite_false]
    · exact ⟨il.1,Nat.add_le_add_left (il.2.trans (le_max_left ..)) 1⟩
    · exact ⟨ir.1,Nat.add_le_add_left (ir.2.trans (le_max_right ..)) 1⟩

theorem vertical_ok {hp : VerticalHeap H D} {cap s t S} (rep : Rep hp cap s t) (x : ℝ)
    (order : t.Ordered S univ) (covers : S.Nonempty → t.Covers S ∅ univ) :
    VerticalAnswer S x (s.vertical hp.vertical x).ret := by
  have localAns := (vertical_path rep x).1
  by_cases hs : S.Nonempty
  · obtain ⟨path,global,he⟩ := path_min t order (covers hs) (mem_univ x)
    cases eq : (s.vertical hp.vertical x).ret with
    | none => rw [eq] at localAns; exact (path.ne_empty localAns).elim
    | some p =>
      rw [eq] at localAns
      refine ⟨t.path_subset order x localAns.1,?_⟩
      rw [mem_activity global,←he,←mem_activity path]; exact localAns.2
  · have empty := Finset.not_nonempty_iff_eq_empty.mp hs
    cases eq : (s.vertical hp.vertical x).ret with
    | none => exact empty
    | some p =>
      rw [eq] at localAns
      exact (hs ⟨p,t.path_subset order x localAns.1⟩).elim

theorem contact_cost {hp : Heap H D} {cap s t} (rep : Rep hp.toVerticalHeap cap s t) (q : Point) (a : Option Point) :
    (s.contact hp.contact q a).time ≤ t.queryBudget (hp.factor*logBudget cap) := by
  induction rep generalizing a with
  | stop => rfl
  | @slot h B n s t hr cap _ ih =>
    have loc := (hp.contact_ok hr q).2
    have rate := Nat.mul_le_mul_left hp.factor (Rebuild.logBudget_mono cap)
    have sub := ih (choose q a (hp.contact h q).ret)
    change _+1+_ ≤ _+1+_; omega
  | cut k _ _ il ir =>
    by_cases cmp : value q a < ↑k <;> simp only [contact,Index.queryBudget,cmp,ite_true,ite_false]
    · exact Nat.add_le_add_left ((il a).trans (le_max_left ..)) 1
    · exact Nat.add_le_add_left ((ir a).trans (le_max_right ..)) 1

theorem contact_search {hp : Heap H D} {cap s t S E} (rep : Rep hp.toVerticalHeap cap s t) (order : t.Ordered S E)
    (q : Point) (feasible : (activity S q).Nonempty) (a : Option Point)
    (old : ∀ p, a = some p → p ∈ S ∧ p.1 < q.1) :
    value q (s.contact hp.contact q a).ret = t.search q (value q a) ∧
    ∀ p, (s.contact hp.contact q a).ret = some p → p ∈ S ∧ p.1 < q.1 := by
  induction rep generalizing a E with
  | stop => exact ⟨rfl,old⟩
  | @slot h B n s t hr cap _ ih =>
    have localAns := (hp.contact_ok hr q).1 (feasible.mono (activity_antitone order.1 q))
    have next := ih order.2 (choose q a (hp.contact h q).ret) (by
      intro p he
      unfold choose at he; split at he
      · exact old p he
      · have mem := localAns.2 p he
        exact ⟨order.1 mem.1,mem.2⟩)
    exact ⟨by simpa [contact,Index.search,localAns.1] using next.1,next.2⟩
  | cut k _ _ il ir =>
    by_cases cmp : value q a < ↑k
    · simpa [contact,Index.search,cmp] using il order.2.1 a old
    · simpa [contact,Index.search,cmp] using ir order.2.2 a old

theorem contact_ok {hp : Heap H D} {cap s t S} (rep : Rep hp.toVerticalHeap cap s t) (q : Point)
    (order : t.Ordered S univ) (covers : S.Nonempty → t.Covers S ∅ univ) (feasible : (activity S q).Nonempty) :
    BoundAnswer S q (s.contact hp.contact q none).ret := by
  have ⟨search,member⟩ := contact_search (hp:=hp) rep order q feasible none (by simp)
  refine ⟨search.trans ?_,member⟩
  change t.search q ⊤ = rightBound S q
  by_cases hs : S.Nonempty
  · rcases eq_or_ne (rightBound S q) ⊤ with h|h
    · exact ((search_unbounded t order (covers hs) feasible).mpr h).trans h.symm
    · obtain ⟨b,he⟩ := WithTop.ne_top_iff_exists.mp h
      exact ((search_verify t order (covers hs)).mpr ((rightBound_eq_iff feasible).mp he.symm)).1.trans he
  · have empty := Finset.not_nonempty_iff_eq_empty.mp hs
    have anti := t.bound_anti_search (b := ⊤) q order le_top
    have top : rightBound S q = ⊤ := by simp [empty,rightBound]
    rw [top] at anti ⊢; exact top_unique anti

end Resident
end DCH.IntervalTree
