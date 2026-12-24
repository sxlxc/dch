module

public import Cslib.Algorithms.Lean.TimeM
public import DCH.Merger.SourceFaceSlots
import Mathlib.Tactic

/-! Remove the old occurrences and then reinsert the labelled rows. Each source probe, two-slot edit and traversal is charged. The proof is per addressed cell and does not traverse the source chain. -/
@[expose] public section
noncomputable section
namespace DCH.Merger
open Set Overlay ApplyShortcuts Reestablish
open scoped Classical
variable {S T : Finset Point} {H : Finset Shortcut} {Z : Set ℝ} {a b c : ℝ}
  {E F : Finset Point} {gs hs : List (MarkerGap S T H)}

namespace SourceFace
variable {l r p q v : Point} {L R D : List Point} {x : ℝ}
local notation "B" => clippedRegion (upperClosure T) H

variable {u v w : Point} {f : Point → Option ℕ} {k : ℕ}

open Cslib.Algorithms.Lean

abbrev Slots := ℕ → Ports

def empty : Slots := fun _ => ⟨none,none⟩

def setPort (f : Point → Option ℕ) (add : Bool) (p : Point) (slots : Slots) : Slots :=
  match f p with
  | none => slots
  | some i => Function.update slots i (if add then (slots i).add p else (slots i).clear p)

def edit (f : Point → Option ℕ) (add : Bool) (slots : Slots) : List Point → TimeM ℕ Slots
  | [] => do
    TimeM.tick 1
    pure slots
  | p::ps => do
    TimeM.tick 96
    edit f add (setPort f add p slots) ps

theorem edit_time (f : Point → Option ℕ) (add : Bool) (slots : Slots) (ps : List Point) :
    (edit f add slots ps).time=96*ps.length+1 := by
  induction ps generalizing slots with
  | nil => simp [edit]
  | cons v vs ih => simp [edit,ih];omega

variable {slots : Slots} {ps : List Point} {P : Point → Prop}

theorem hit_port {add : Bool} (eq : f p=some k) :
    setPort f add p slots k=if add then (slots k).add p else (slots k).clear p := by
  simp [setPort,eq]

theorem off_port {add : Bool} (ne : f p≠some k) : setPort f add p slots k=slots k := by
  cases h : f p with
  | none => simp [setPort,h]
  | some j =>
    have diff : k≠j := fun e => ne (by rw [h,e])
    simp [setPort,h,diff]

theorem erase_spec (slots : Slots) (f : Point → Option ℕ) (ps : List Point) (k : ℕ) (q : Point) :
    ((edit f false slots ps).ret k).Has q ↔ (slots k).Has q ∧ ¬(q∈ps ∧ f q=some k) := by
  induction ps generalizing slots with
  | nil => simp [edit]
  | cons v vs ih =>
    simp only [edit,TimeM.ret_bind,ih,List.mem_cons]
    by_cases hit : f v=some k
    · rw [hit_port hit]
      simp only [Bool.false_eq_true,ite_false,Ports.cleared]
      grind
    · rw [off_port hit]
      grind

theorem insert_spec (limit : Confined P) (initial : ∀v,(slots k).Has v → P v)
    (allowed : ∀v∈ps,f v=some k → P v) (q : Point) :
    ((edit f true slots ps).ret k).Has q ↔ (slots k).Has q ∨ q∈ps ∧ f q=some k := by
  induction ps generalizing slots with
  | nil => simp [edit]
  | cons v vs ih =>
    obtain ⟨head,tail⟩ := List.forall_mem_cons.mp allowed
    have inserted (z : Point) : (setPort f true v slots k).Has z ↔
        (slots k).Has z ∨ z=v ∧ f v=some k := by
      by_cases hit : f v=some k
      · rw [hit_port hit]
        simpa only [hit,ite_true,and_true] using Ports.added limit initial (head hit) z
      rw [off_port hit]
      simp [hit]
    have valid : ∀z,(setPort f true v slots k).Has z → P z := by
      intro z h
      rcases (inserted z).mp h with old|⟨rfl,h⟩
      · exact initial _ old
      · exact head h
    simp only [edit,TimeM.ret_bind,ih valid tail,inserted,List.mem_cons]
    grind

def rewritePorts (f g : Point → Option ℕ) (slots : Slots) (old new_ : List Point) : TimeM ℕ Slots := do
  let clear ← edit f false slots old
  edit g true clear new_

theorem rewrite_cost (f g : Point → Option ℕ) (slots : Slots) (old new_ : List Point) :
    (rewritePorts f g slots old new_).time=96*(old.length+new_.length)+2 := by
  simp only [rewritePorts,TimeM.time_bind,edit_time]
  omega

theorem rewrite_spec {g : Point → Option ℕ} {old new_ : List Point}
    (limit : Confined P)
    (target : ∀p,P p ↔ ((slots k).Has p ∧ ¬(p∈old ∧ f p=some k)) ∨ p∈new_ ∧ g p=some k) :
    ∀p,((rewritePorts f g slots old new_).ret k).Has p ↔ P p := by
  have init (p) (h : ((edit f false slots old).ret k).Has p) :=
    (target p).mpr (.inl ((erase_spec ..).mp h))
  have ok (p) (m : p∈new_) (e : g p=some k) := (target p).mpr (.inr ⟨m,e⟩)
  intro p
  simp only [rewritePorts,TimeM.ret_bind,insert_spec limit init ok,erase_spec]
  exact (target p).symm

end SourceFace

end DCH.Merger
