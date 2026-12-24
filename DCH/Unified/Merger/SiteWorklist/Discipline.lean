module

public import DCH.Unified.Merger.SiteWorklist.Invoice
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.SiteWorklist
open PointerMachine HeapFrame DCH.Unified.JoinDelete CertRefine SplitterIO
open FingerTree24Mut (Step Item)
open FingerTree24SplitJoin (Rep)
open Splitter (physSplitter firstPtr lastPtr values)
open scoped Classical

namespace Active
open DCH.Merger Inversion
open FingerTree24Mut (C_pot_del)
variable {S T : Finset Point} {H : Finset Shortcut} {d : Atlas S T H}
    {base : Rows 10} {valid : Site → Prop} {s : Memory} {x : Site} {xs ys : List Site}

abbrev Decoder (S T : Finset Point) (H : Finset Shortcut) := Rows 10 → Atlas S T H
abbrev Invariant := Rows 10 → Site → Prop

/-- The local obligations on the geometric representation. They refer to
single descriptors and changes, with no hypothesis about a loop execution,
its length, its costs, or its final output. -/
structure Discipline (read : Decoder S T H) (owed : Word → Bool) (legal : Invariant) : Prop where
  prepare : ∀ f x, legal f x → ∀ s : Memory, (view s).reg 33 = .nil →
    ∃ a b valid, Descriptors f x a b ∧
      Input (read f) f valid x (selected s x a b) ∧ Charges owed f x (selected s x a b)
  preserve : ∀ f x, legal f x → ∀ act g kids bands, Charges owed f x act →
    Move (read f) f x act g kids bands → ∀ y ∈ kids, legal g y
  grow : ∀ f g, Seed.Contains f g → ∀ x, legal f x → legal g x

variable {owed : Word → Bool} {g : Rows 10} {act : Action} {kids bands : List Site}

theorem Move.grow (m : Move d base x act g kids bands) : Seed.Contains base g := by
  cases m <;> try exact fun _ _ lk => lk
  rename_i b u is zs ds q bill ctx data eq tr live n
  intro i r lk
  have ne : i ≠ freshId u := fun h => n (h ▸ Finmap.mem_of_lookup_eq_some lk)
  rw [Finmap.lookup_insert_of_ne _ ne,lk]

def capacity (owed : Word → Bool) (base : Rows 10) (xs ys : List Site) :=
  base.keys.card+spaceRate*(mass xs+mass ys+3*budget owed xs)+3

theorem Stacks_peak (st : Stacks base (view s) (x::xs) ys) :
    s.size+room x+3 ≤ capacity owed base (x::xs) ys := by
  obtain ⟨_,g,out,pending⟩ := st
  have le : s.size ≤ g.keys.card+(physSplitter.C+1)*mass (x::xs) := pending.space
  have ar := out.space
  let n := mass (x::xs)+mass ys+3*budget owed (x::xs)
  have m : (physSplitter.C+1)*(mass (x::xs)+mass ys) ≤ (physSplitter.C+1)*n :=
    Nat.mul_le_mul_left _ (Nat.le_add_right ..)
  have r : room x ≤ physSplitter.C*n := Nat.mul_le_mul_left _ (show weight x ≤ n by
    unfold n; rw [show mass (x::xs) = weight x+mass xs from rfl];omega)
  rw [Nat.mul_add] at m
  change _ ≤ base.keys.card+spaceRate*n+3
  rw [spaceRate,Nat.add_mul]
  omega

@[simp] theorem budget_append (owed : Word → Bool) (xs ys : List Site) :
    budget owed (xs++ys) = budget owed xs+budget owed ys := by simp [budget]

theorem Move.smaller (m : Move d base x act g kids bands) (ok : Charges owed base x act)
    (xs ys : List Site) :
    budget owed (kids++xs) < budget owed (x::xs) ∧
    capacity owed g (kids++xs) (bands++ys) ≤ capacity owed base (x::xs) ys ∧
    bands.reverse = bands := by
  obtain ⟨dec,le,sz,rev⟩ := descent m ok
  have eq : budget owed (x::xs) = score owed x+budget owed xs := rfl
  refine ⟨by rw [budget_append,eq];omega,?_,rev⟩
  have v : mass (kids++xs)+mass (bands++ys)+3*budget owed (kids++xs)+1 ≤
      mass (x::xs)+mass ys+3*budget owed (x::xs) := by
    rw [mass_append,mass_append,budget_append,eq,show mass (x::xs) = weight x+mass xs from rfl]
    omega
  have h := Nat.mul_le_mul_left spaceRate v
  rw [Nat.mul_succ] at h
  have pos : 0 < spaceRate := by unfold spaceRate;omega
  unfold capacity;omega

end Active

end DCH.Unified.Merger.SiteWorklist
