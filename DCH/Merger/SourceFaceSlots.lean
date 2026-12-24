module

public import DCH.Merger.SourceFaceCursor
import Mathlib.Tactic

/-! Two pointer fields on each source edge hold its surviving clipped rows. Clearing and insertion inspect only those two fields. Repeated writes of a row are idempotent. -/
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

structure Ports where
  first : Option Point
  second : Option Point

def Ports.Has (s : Ports) (p : Point) := s.first=some p ∨ s.second=some p

def Ports.clear (s : Ports) (p : Point) : Ports :=
  ⟨if s.first=some p then none else s.first,if s.second=some p then none else s.second⟩

def Ports.add (s : Ports) (p : Point) : Ports :=
  if s.first.isSome then
    if s.first=some p then s else ⟨s.first,some p⟩
  else ⟨some p,s.second⟩

def Ports.pointer (s : Ports) : Option Point := s.first.or s.second

variable {s : Ports}

theorem Ports.has_pointer (h : s.Has p) : ∃q,s.pointer=some q ∧ s.Has q := by
  cases eq : s.first with
  | some u => exact ⟨u,by simp [pointer,eq],.inl eq⟩
  | none =>
    have two := h.resolve_left (by simp [eq])
    exact ⟨p,by simp [pointer,eq,two],h⟩

theorem Ports.cleared (s : Ports) (p q : Point) :
    (s.clear p).Has q ↔ s.Has q ∧ q≠p := by
  simp only [clear,Has]
  split_ifs <;> grind

def Confined (P : Point → Prop) : Prop := ∃u v,∀p,P p → p=u ∨ p=v

theorem Ports.added {P : Point → Prop} (limit : Confined P) (bounded : ∀v,s.Has v → P v)
    (h : P p) (q : Point) : (s.add p).Has q ↔ s.Has q ∨ q=p := by
  obtain ⟨u,v,pair⟩ := limit
  cases eq : s.first with
  | none => simp [add,Has,eq,eq_comm,or_comm]
  | some z =>
    have mz := pair _ (bounded z (.inl eq))
    by_cases same : z=p
    · simp only [add,Has,eq,Option.isSome_some,ite_true,same]
      grind
    have mp := pair _ h
    have hit (m : s.second=some q) := pair _ (bounded q (.inr m))
    simp only [add,Has,eq,Option.isSome_some,ite_true,Option.some.injEq,same,ite_false]
    grind

theorem contact_limit (edge : Adjacent (upperVertices T) l r) (H : Finset Shortcut) :
    Confined (fun p => p∈ClippedChain T H ∧ Contact l r p) := by
  by_cases yes : ∃p∈ClippedChain T H,Contact l r p
  · obtain ⟨p,hp,c⟩ := yes
    obtain ⟨a,b,h⟩ := endpoints edge hp c
    exact ⟨a,b,fun _ hq => h _ hq.1 hq.2⟩
  exact ⟨l,r,fun p hp => (yes ⟨p,hp⟩).elim⟩

end SourceFace

end DCH.Merger
