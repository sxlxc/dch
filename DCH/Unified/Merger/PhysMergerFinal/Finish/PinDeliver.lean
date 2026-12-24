module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.OwnerPatchFinish
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Finish
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreBack DisjointCoreFront DisjointCoreWindow PerturbCmp Filter
open SpineCore SpineBack MergerBands
open DCH.JoinDelete.Physical (Directory)
open TieBookWrapper (Heap Name Split volume values delivered)
open scoped Classical
open Start.Launch (StageWidth Report Register Refreshed)
set_option maxRecDepth 4096
set_option maxHeartbeats 800000
namespace Repair
open GraphRows
variable {x : Data} {before g dst placed : Heap} {tab : IncidentTable} {w : SpineBack.Window}
  {notes : Notes} {flip : Bool} {J : Inputs} {G : Finset Point} {root : ℕ}

structure SafeMask (x : Data) (w : SpineBack.Window) (h : Heap) : Prop where
  shelter : ∀ d, ∀ v ∈ x.lane d, masked x h v.addr → SpineFront.Sheltered (x.lane d) v
  cuts : ∀ d, ∀ v ∈ (w.cuts d).mid, ¬ masked x h v.addr
  limits : ∀ d i, w.limit d = .ptr i → ¬ masked x h i
  reset : ∀ z ∈ w.sites.mid, z.hi.kind = .equality → ¬ masked x h z.hi.vertex.addr

theorem prepared_triple {dest : OwnerPatch.Map} {initial : Heap}
    (run : Cleared flip notes before initial) (pass : OpenPin.Runs (tailNotes notes) initial g)
    (prior : Restored x placed before)
    (frame : GraphRows.PinsOnly x before g)
    (links : OwnerPatch.Returns (moreNotes notes) g dst)
    (effect : OwnerPatch.Effect g dst (moreNotes notes) dest OwnerPatch.keys)
    (clear : ∀ d, w.dirty d = []) (safe : SafeMask x w before)
    (loc : ∀ i ∈ x.all.map Loc.addr, dst.lookup i = before.lookup i)
    (ready : Incoming x tab w J G root placed (canonical x dst)) :
    ∃ setup : Prepared x tab w J G root placed before,
      setup.code = triple flip ∧ setup.masks = masked x before ∧ setup.accepts notes := by
  have pack : Packed (masked x before) (canonical x dst) dst := by
    apply (packed x dst).change
    intro i _
    by_cases m : i ∈ x.all.map Loc.addr
    · simp only [masked,scalarTag,loc i m]
    simp [masked,m]
  have delivery : DeliveryRows before (canonical x dst) := by
    refine ⟨(canonical_keys ..).trans (effect.keys.trans frame.keys),?_⟩
    intro i r lk
    obtain ⟨_,mid,low⟩ := effect.delivery.low i _ (pack.read lk)
    obtain ⟨_,old,same⟩ := frame.same i _ mid
    exact ⟨_,old,fun j lt => (same j (by omega)).trans
      ((low _ lt).trans (compress_other (by omega)))⟩
  exact ⟨⟨triple flip,fun v => v = notes,_,_,_,pack,fun _ e => e.1,safe.shelter,safe.cuts,
    clear,safe.limits,safe.reset,fun _ eq => eq.symm ▸ triple_runs run pass links,
    delivery,prior,ready⟩,rfl,rfl,rfl⟩

end Repair

end DCH.Unified.Merger.PhysMergerFinal.Finish
