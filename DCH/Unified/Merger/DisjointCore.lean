module
public import DCH.Unified.Merger.DisjointCore.ArchiveSpacing
public import DCH.Unified.Merger.DisjointCore.ReclaimLive
public import DCH.Unified.Merger.DisjointCore.ReleaseSources
public import DCH.Unified.Merger.DisjointCore.SeedWings
public import DCH.Unified.Merger.DisjointCore.BuildOwner
public import DCH.Unified.Merger.DisjointCore.Finish
public import DCH.Unified.Merger.DisjointCore.Populate
public import DCH.Unified.Merger.DisjointCore.ShadowBank
public import DCH.Unified.Merger.DisjointCore.OwnedPoints
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCore
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open TieBookWrapper (Heap Row leftRead rightRead)
open scoped Classical

open DCH.JoinDelete.Physical (Directory)
open TieBookWrapper (Name volume bit)

/- Check the public signatures against the structural and retirement
fields of TieBookWrapper.DisjointPaddedMerger. -/
example : Directory → ℕ → Inputs → Finset Point → Name → ℕ → Heap → Prop := CoreRep

example : ∀ {d r I H u k h}, CoreRep d r I H u k h → r ∈ h.keys :=
  @CoreRep.root_mem

example : ∀ {d r I H u k h}, CoreRep d r I H u k h → h.keys.card ≤ C_core * volume I :=
  @CoreRep.live_space

example : ∀ {d r I H u k h}, CoreRep d r I H u k h →
    (∀ p ∈ I.points, d.base p ∉ h.keys) ∧ Set.InjOn d.base (↑I.points : Set Point) :=
  @CoreRep.base_disjoint

example : ∀ {d r I H u k h}, CoreRep d r I H u k h →
    ∀ p ∈ I.visible, ∃ row, h.lookup (u p) = some row ∧
      row 0 = .ptr (d.base p) ∧ row 4 = bit (Tie.leader I H p) :=
  @CoreRep.locator_base

example : ∀ {d r I H u k h}, CoreRep d r I H u k h → Set.InjOn u (Tie.Book.scope I) :=
  @CoreRep.inj_loc

example : ∀ {d r I H u k h}, CoreRep d r I H u k h →
    ∀ i row, h.lookup i = some row → ∀ j : Fin 10, ∀ a, row j = .ptr a →
      a ∈ h.keys ∨ ∃ p ∈ I.points, a = d.base p :=
  @CoreRep.closed_ptrs

example : ∀ {d e r I H u k h}, CoreRep d r I H u k h →
    (∀ p ∈ I.points, e.base p = d.base p) → CoreRep e r I H u k h :=
  @CoreRep.rep_congr_dir

example : ∀ {d r I H u k h} (s : Store R_core 10) (f : Heap),
    CoreRep d r I H u k h → s.heap = h ∪ f → h.Disjoint f →
    s.reg ⟨9,by have := hregs;omega⟩ = .ptr r →
    ∃ t w, reclaimCoreRoutine.Runs s t w s.size ∧ t.heap = f ∧ w ≤ C_core*(1+h.keys.card) :=
  @reclaimCore_runs

end DCH.Unified.Merger.DisjointCore
