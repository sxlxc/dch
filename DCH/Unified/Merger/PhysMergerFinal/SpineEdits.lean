module

public import DCH.Unified.Merger.PhysMergerFinal.Ready
public import DCH.Unified.Merger.TieBookWrapper
import Mathlib.Tactic

/-! Assemble the physical merger from the two edits of a merger with a spine.
The two routines share a register bank, a representation and a potential.
Creation and reclamation use the same bank via the static adapter. -/

@[expose] public section
noncomputable section
namespace DCH.Unified
open PointerMachine DCH.Merger
open Merger.DisjointCore (R_core hregs)
open Merger.PhysMergerFinal (Ready createReady_runs)
open Merger.SpineCore (C_spine C_spine_create hC_spine)
open Merger.TieBookWrapper (Heap volume Returned values delivered DisjointPaddedMerger)
open Merger.PhysMergerFinal.StaticCore
open scoped Classical

/-- A flip changes which occurrence leads at a shared visible point. Replacement
consumes the prepared occurrence and returns the internal report. The caller
owns that report and the core retains the credit in its updated representation. -/
structure SpineEdits where
  regs : ℕ
  width : R_core ≤ regs
  C : ℕ
  allowance : max C_spine_create C_spine ≤ C
  flipCore : Bool → Routine regs 10
  replaceCore : Bool → Routine regs 10
  flipCore_runs : ∀ {d r I H u k h} (side : Bool) (p : Point) (s : Store regs 10) (f : Heap),
    Ready d r I H u k h → I.Legal → Tie.Flags I H → p ∈ I.visible →
    p ∈ I.left → p ∈ I.right → Tie.leader I H p = side →
    s.heap = h ∪ f → h.Disjoint f → DirStored10 d f I.points →
    s.reg ⟨9, by have := hregs; omega⟩ = .ptr r →
    s.reg ⟨0, by have := hregs; omega⟩ = .ptr (u p) →
    ∃ t u' k' h' w, (flipCore side).Runs s t w (C * volume I + f.keys.card) ∧
      t.heap = h' ∪ f ∧ h'.Disjoint f ∧ t.reg ⟨9, by have := hregs; omega⟩ = .ptr r ∧
      t.reg ⟨0, by have := hregs; omega⟩ = .ptr (u' p) ∧
      Ready d r I (Tie.prepare I H (!side) p) u' k' h' ∧
      (∀ q ∈ I.visible, q ≠ p → u' q = u q) ∧ w + k' ≤ k + C
  replaceCore_runs : ∀ {d r I H u k h} (side : Bool) (p : Point) (L : List Point)
      (s : Store regs 10) (f : Heap) (a : List ℕ),
    let K := Tie.prepare I H side p
    Ready d r I K u k h → I.Legal → Tie.Flags I H → LegalReplace I side p L → p ∉ L →
    Tie.leader I K p = side → s.heap = h ∪ f → h.Disjoint f →
    DirStored10 d f (I.points ∪ L.toFinset) →
    s.reg ⟨9, by have := hregs; omega⟩ = .ptr r →
    s.reg ⟨0, by have := hregs; omega⟩ = .ptr (u p) →
    Packet10 d f (s.reg ⟨1, by have := hregs; omega⟩) L a → a.Nodup →
    let J := I.replace side p L
    let G := Tie.retire K side p
    ∃ t u' k' h' w, (replaceCore side).Runs s t w (C * (volume I + L.length) + f.keys.card) ∧
      t.reg ⟨9, by have := hregs; omega⟩ = .ptr r ∧ Ready d r J G u' k' h' ∧
      Returned (values d J G u') t.heap h' f
        (t.reg ⟨0, by have := hregs; omega⟩) (delivered I J p) ∧
      (∀ q ∈ I.visible, q ≠ p → u' q = u q) ∧ w + k' ≤ k + C * (1 + L.length + (I.report J).length)

/-- Complete the internal merger using the existing initialization, structural
invariants and sweep. The bank embedding preserves the public register numbers. -/
def SpineEdits.core (E : SpineEdits) : DisjointPaddedMerger :=
  let bound := (le_max_right _ _).trans E.allowance
  let rep := repObligations bound
  { regs := E.regs
    hregs := hregs.trans E.width
    C := E.C
    hC := hC_spine.trans_le bound
    createCore := liftCreate E.width
    flipCore := E.flipCore
    replaceCore := E.replaceCore
    reclaimCore := liftReclaim E.width
    CoreRep := Ready
    root_mem := fun a => rep.root_mem a.rep
    live_space := fun a => rep.live_space a.rep
    base_disjoint := fun a => rep.base_disjoint a.rep
    locator_base := fun a => rep.locator_base a.rep
    inj_loc := fun a => rep.inj_loc a.rep
    closed_ptrs := fun a => rep.closed_ptrs a.rep
    rep_congr_dir := fun a same => ⟨rep.rep_congr_dir a.rep same,a.guards⟩
    createCore_runs := createReady_runs E.width E.allowance
    flipCore_runs := E.flipCore_runs
    replaceCore_runs := E.replaceCore_runs
    reclaimCore_runs := fun s f a => reclaimCore_lifted_runs E.width bound s f a.rep }

/-- Recover stable public locators and remove the prepared tie state. -/
def SpineEdits.physMerger (E : SpineEdits) : PhysMerger :=
  Merger.TieBookWrapper.physMerger_of_core E.core

end DCH.Unified
