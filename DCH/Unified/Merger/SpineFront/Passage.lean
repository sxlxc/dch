module
public import DCH.Unified.Merger.SpineFront.GuardHistory
import Mathlib.Tactic

/-! Detect changes to the two guards of the cut owning the removed vertex.
An entry records the previous cache, an exit records the next cache. -/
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

def Turn (p : Loc) (east : Bool) (u v : Loc) :=
  if east then u.shortcut = p.shortcut ∧ v.shortcut ≠ p.shortcut
  else u.shortcut ≠ p.shortcut ∧ v.shortcut = p.shortcut

def edge (p : Loc) (east : Bool) (u v : Loc) (w : Option Loc) :=
  if Turn p east u v then some (if east then v else u) else w

def follow (p : Loc) (east : Bool) (u : Loc) (vs : List Loc) (w : Option Loc) : Option Loc :=
  match vs with
  | [] => w
  | v :: vs => follow p east v vs (edge p east u v w)

def picked (lo p hi : Loc) (vs : List Loc) (east : Bool) :=
  follow p east lo (vs ++ [hi]) none

def On (p : Loc) (east : Bool) (lane : List Loc) (v : Loc) :=
  ∃ l r, Consecutive lane l r ∧ Turn p east l r ∧ (if east then r else l) = v

variable {p u v w lo hi : Loc} {vs : List Loc} {east : Bool} {z : Option Loc}

theorem on_cons {l : Loc} :
    On p east (u :: l :: vs) v ↔
      (Turn p east u l ∧ (if east then l else u) = v) ∨ On p east (l :: vs) v := by
  constructor
  · rintro ⟨a,b,⟨pre,post,eq⟩,hit,out⟩
    cases pre with
    | nil =>
      simp only [List.nil_append,List.cons.injEq] at eq
      obtain ⟨rfl,rfl,rfl⟩ := eq
      exact .inl ⟨hit,out⟩
    | cons t ts =>
      exact .inr ⟨a,b,⟨ts,post,(List.cons.inj eq).2⟩,hit,out⟩
  rintro (⟨hit,out⟩|⟨a,b,⟨pre,post,eq⟩,hit,out⟩)
  · exact ⟨_,_,⟨[],vs,rfl⟩,hit,out⟩
  exact ⟨_,_,⟨u::pre,post,congrArg (u :: ·) eq⟩,hit,out⟩

theorem found (eq : follow p east u vs z = some v) :
    z = some v ∨ On p east (u :: vs) v := by
  induction vs generalizing u z with
  | nil => exact .inl eq
  | cons l vs ih =>
    rcases ih (u:=l) eq with hit|hit
    · unfold edge at hit
      split at hit
      · exact .inr (on_cons.mpr (.inl ⟨by assumption,Option.some.inj hit⟩))
      exact .inl hit
    exact .inr (on_cons.mpr (.inr hit))

theorem missed (eq : follow p east u vs z = none) :
    z = none ∧ ∀ v, ¬On p east (u :: vs) v := by
  induction vs generalizing u z with
  | nil =>
    refine ⟨eq,?_⟩
    rintro v ⟨a,b,⟨pre,post,cut⟩,_⟩
    have := congrArg List.length cut
    simp at this
    omega
  | cons l vs ih =>
    obtain ⟨prev,off⟩ := ih (u:=l) eq
    have skip : ¬ Turn p east u l := by intro h;simp [edge,h] at prev
    refine ⟨by simpa [edge,skip] using prev,?_⟩
    intro v hit
    exact (on_cons.mp hit).elim (fun q => skip q.1) (off _)

theorem On.mem (hit : On p east vs v) : v ∈ vs ∧ v.shortcut ≠ p.shortcut ∧
    ∃ w ∈ vs, w.shortcut = p.shortcut := by
  obtain ⟨a,b,adj,turn,rfl⟩ := hit
  cases east
  · exact ⟨adj.mem.1,turn.1,_,adj.mem.2,turn.2⟩
  exact ⟨adj.mem.2,turn.2,_,adj.mem.1,turn.1⟩

theorem picked_hit (eq : picked lo p hi vs east = some v) :
    On p east (lo :: vs ++ [hi]) v :=
  (found eq).resolve_left (by simp)

end Passage
end DCH.Unified.Merger.SpineFront
