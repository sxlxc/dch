module
public import DCH.Unified.Merger.SpineFront.FinalLane
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.SpineFront
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront DisjointCoreWindow PerturbCmp Filter SpineCore
open TieBookWrapper (Heap Row Split Name volume)
open DCH.JoinDelete.Physical (Directory)
open scoped Classical

open Crossing ArchivePath Sweep Extract CutList

def readyRoutine (flip : Bool) := Routine.seq (arg 19) (indexedEdit flip) (stage flip)
def readyTime (flip : Bool) (xs : List Point) := 69 + guardTime flip xs + 1 + stageTime

structure Edited (root : ℕ) (I J : Inputs) (K G : Finset Point) (u u' : Name)
    (b flip : Bool) (p : Point) (xs : List Point) (h f : Heap) (s t : FrontMem)
    (owned ext : Heap) (x data : Data) (a : Anchors) (lo hi : Loc)
    (rows : List (Bool × SiteData)) (l r : List ℕ) (vs : List Loc) : Prop extends
    OwnerEdit root I J K G u u' b flip p xs h f s t owned ext x data a lo hi rows l r vs where
  live : ∀ d, ∀ v ∈ data.lane d, TaggedLane.ViewLive ext v (TaggedLane.MaskedAt x h v)
  cache : ∀ v ∈ x.all, v ≠ a.pivot → ext.lookup v.cache = h.lookup v.cache
  indices : ∃ base old tab ws,
    ViewGraph x root base old tab ∧ SpineOverlay x old h ∧ Snapshot x lo a.pivot hi root ws ∧
    ∀ v ∈ x.all, active a.pivot flip v →
      (∃ u : IncidentRec, u.addr = (tab v).addr ∧ ext.lookup u.addr = some (incidentRow u)) ∧
      Cleared x lo a.pivot hi (ids rows) ext (tab v).addr ∧
      (∀ j, damageMask x a.pivot flip tab ws (tab v).addr j →
        ∀ row, ext.lookup (tab v).addr = some row → row j = .nil)
  audit : ∃ before tab ws base old v, ViewGraph x root base old tab ∧ SpineOverlay x old h ∧
    GuardedEdit root I J K G u u' b flip p xs h f (frontBase s) v
      owned before x data a lo hi rows l r vs ∧ Snapshot x lo a.pivot hi root ws ∧
    StageLog x root lo a.pivot hi flip tab ws before ext (ids rows)

end DCH.Unified.Merger.SpineFront
