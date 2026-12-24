module

public import DCH.Unified.Merger.PhysMergerFinal.SpineEdits
public import DCH.Unified.Merger.DisjointCoreFront.Stage
public import DCH.Unified.Merger.SpineBack.Routine
import Mathlib.Tactic

/-! A single contract for both edit modes. A flip is an internal singleton
edit. Its input point already belongs to the old directory, and it returns
the new locator in a register without transferring any packet cells. -/

@[expose] public section
noncomputable section
namespace DCH.Unified
open PointerMachine DCH.Merger
open Merger.DisjointCore (R_core hregs)
open Merger.DisjointCoreFront (PerturbedEdit Supplied supplied_replace)
open Merger.PhysMergerFinal (Ready)
open Merger.SpineCore (C_spine C_spine_create)
open Merger.SpineBack (Output flipUnits)
open Merger.TieBookWrapper (Split volume)
open scoped Classical

/-- The mode and side select a fixed routine. Register 0 points to the pivot,
register 9 to the root, and register 1 supplies the packet for replacement. -/
def SpineEditRuns {R : ℕ} (width : R_core ≤ R) (A : ℕ)
    (code : Bool → Bool → Routine R 10) : Prop :=
  ∀ {D root I K u k h J G side p xs flip f} {s : Store R 10},
    Ready D root I K u k h →
    PerturbedEdit I K side p xs J G flip →
    Split s.heap h f →
    s.reg ⟨0, by have := hregs; omega⟩ = .ptr (u p) →
    s.reg ⟨9, by have := hregs; omega⟩ = .ptr root →
    DirStored10 D f (I.points ∪ xs.toFinset) →
    Supplied D f (s.reg ⟨1, by have := hregs; omega⟩) flip xs →
    ∃ t u' k' h' w, (code flip side).Runs s t w (A * (volume I + xs.length) + f.keys.card) ∧
      t.reg ⟨9, by have := hregs; omega⟩ = .ptr root ∧
      Ready D root J G u' k' h' ∧
      Output flip D I J G p u' t.heap h' f (t.reg ⟨0, by have := hregs; omega⟩) ∧
      (∀ q ∈ I.visible, q ≠ p → u' q = u q) ∧
      w + k' ≤ k + A * (1 + xs.length + (I.report J).length)

private theorem flip_space {A C : ℕ} (cap : A * 2 ≤ C) (I : Inputs) (p : Point) :
    A * (volume I + [p].length) ≤ C * volume I := by
  apply le_trans _ (Nat.mul_le_mul_right (volume I) cap)
  rw [Nat.mul_assoc]
  exact Nat.mul_le_mul_left A (by simp only [volume, List.length_singleton]; omega)

/-- Double the edit rate to pay for a flip, which consumes two units of work
and at most twice the old volume. Both modes use the same potential. -/
def SpineEdits.ofEdit {R : ℕ} {width : R_core ≤ R} {A : ℕ}
    {code : Bool → Bool → Routine R 10} (runs : SpineEditRuns width A code) : SpineEdits :=
  let C := max (max C_spine_create C_spine) (A * 2)
  have twice : A * 2 ≤ C := le_max_right ..
  have bound : A ≤ C := (Nat.le_mul_of_pos_right A (by decide : 0 < 2)).trans twice
  { regs := R
    width := width
    C := C
    allowance := le_max_left ..
    flipCore := code true
    replaceCore := code false
    flipCore_runs := by
      intro D root I K u k h side p s f rep legal flags vis left right win heap sep dir top ptr
      have domain : I.points ∪ [p].toFinset = I.points := by
        exact Finset.union_eq_left.mpr (by simpa using Tie.visible_point vis)
      have stored : DirStored10 D f (I.points ∪ [p].toFinset) := domain.symm ▸ dir
      obtain ⟨t,v,j,g,w,run,root',rep',out,keep,paid⟩ :=
        runs (s:=s) rep (.flip legal flags vis left right win) ⟨heap,sep⟩ ptr top stored
          (fun bad => Bool.noConfusion bad)
      simp only [Output, ite_true] at out
      have units : 1 + [p].length + (I.report I).length = 2 := flipUnits I p
      rw [units] at paid
      exact ⟨t,v,j,g,w,run.mono le_rfl (Nat.add_le_add_right (flip_space twice I p) _),
        out.1,out.2.1,root',out.2.2,rep',keep,paid.trans (Nat.add_le_add_left twice _)⟩
    replaceCore_runs := by
      intro D root I H u k h side p xs s f a K rep legal flags edit gone _ heap sep dir top ptr pkt _
      obtain ⟨t,v,j,g,w,run,root',rep',out,keep,paid⟩ :=
        runs (s:=s) rep (.replace legal flags edit gone) ⟨heap,sep⟩ ptr top dir
          (supplied_replace dir pkt)
      exact ⟨t,v,j,g,w,run.mono le_rfl (Nat.add_le_add_right (Nat.mul_le_mul_right _ bound) _),
        root',rep',out,keep,paid.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ bound) _)⟩ }

end DCH.Unified
