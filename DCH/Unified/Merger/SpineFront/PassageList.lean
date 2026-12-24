module
public import DCH.Unified.Merger.SpineFront.PassageRead
import Mathlib.Tactic

/-! The packet scan sees all new guard transitions. Every transition outside
its closed range was already present on the old lane. -/
@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.SpineFront
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront DisjointCoreWindow PerturbCmp Filter SpineCore
open TieBookWrapper (Heap Row Split Name volume)
open DCH.JoinDelete.Physical (Directory)
open scoped Classical
open DisjointCoreCreate.Bridge Extract CutList

namespace Passage

variable {p u v w lo hi : Loc} {vs pre tail : List Loc} {east : Bool} {z : Option Loc}

theorem join (xs ys : List Loc) (a : Loc) :
    On p east (xs ++ a :: ys) v ↔ On p east (xs ++ [a]) v ∨ On p east (a :: ys) v := by
  induction xs with
  | nil =>
    simp only [List.nil_append]
    refine ⟨.inr,fun h => h.resolve_left ?_⟩
    exact missed (p:=p) (east:=east) (u:=a) (vs:=[]) (z:=none) rfl |>.2 v
  | cons b xs ih =>
    cases xs with
    | nil => simp only [List.cons_append,List.nil_append,on_cons];tauto
    | cons c xs =>
      simp only [List.cons_append] at ih ⊢
      rw [on_cons,ih,on_cons (u:=b)]
      tauto

theorem on_splice :
    On p east ((pre ++ [lo]) ++ vs ++ hi :: tail) v ↔
      On p east (pre ++ [lo]) v ∨ On p east (lo :: vs ++ [hi]) v ∨
      On p east (hi :: tail) v := by
  simp only [List.append_assoc,List.nil_append,List.cons_append]
  rw [join pre (vs ++ hi :: tail) lo,←List.cons_append,join (lo::vs) tail hi]
  rfl

theorem inherited (o : On p east ((pre ++ [lo]) ++ vs ++ hi :: tail) v)
    (skip : picked lo p hi vs east = none) :
    On p east (pre ++ lo :: p :: hi :: tail) v := by
  have no : ¬On p east (lo :: vs ++ [hi]) v := (missed skip).2 v
  have eq : pre ++ lo :: p :: hi :: tail =
      (pre ++ [lo]) ++ [p] ++ hi :: tail := by simp
  rw [eq,on_splice]
  rcases on_splice.mp o with a|b|c
  · exact .inl a
  · contradiction
  exact .inr (.inr c)

theorem first_enter {u w : Loc} (off : u.shortcut ≠ p.shortcut)
    (hit : w ∈ u :: vs) (atW : w.shortcut = p.shortcut) :
    ∃ v, On p false (u :: vs) v := by
  induction vs generalizing u with
  | nil =>
    rw [List.mem_singleton.mp hit] at atW
    contradiction
  | cons a xs ih =>
    by_cases yes : a.shortcut = p.shortcut
    · exact ⟨u,on_cons.mpr (.inl ⟨⟨off,yes⟩,rfl⟩)⟩
    obtain ⟨v,e⟩ := ih (u:=a) yes ((List.mem_cons.mp hit).resolve_left
      (by rintro rfl;contradiction))
    exact ⟨v,on_cons.mpr (.inr e)⟩

theorem reverse (hit : On p false vs.reverse v) : On p true vs v := by
  obtain ⟨l,r,⟨a,b,eq⟩,turn,rfl⟩ := hit
  exact ⟨r,l,⟨b.reverse,a.reverse,by simpa using congrArg List.reverse eq⟩,
    ⟨turn.2,turn.1⟩,rfl⟩

theorem last_leave {u w : Loc} (off : u.shortcut ≠ p.shortcut)
    (hit : w ∈ vs ++ [u]) (atW : w.shortcut = p.shortcut) :
    ∃ v, On p true (vs ++ [u]) v := by
  obtain ⟨v,e⟩ := first_enter (vs:=vs.reverse) off (w:=w) (by
    simpa [or_comm] using hit) atW
  exact ⟨v,reverse (by simpa using e)⟩

theorem found_on {t : Loc}
    (old : ∀ v, On p east (pre ++ lo :: p :: hi :: tail) v → v = t)
    (exists_ : ∃ v, On p east ((pre ++ [lo]) ++ vs ++ hi :: tail) v) :
    On p east ((pre ++ [lo]) ++ vs ++ hi :: tail) ((picked lo p hi vs east).getD t) := by
  cases e : picked lo p hi vs east with
  | some v => exact on_splice.mpr (.inr (.inl (picked_hit e)))
  | none =>
    obtain ⟨v,o⟩ := exists_
    rw [←old v (inherited o e)]
    exact o

end Passage
end DCH.Unified.Merger.SpineFront
