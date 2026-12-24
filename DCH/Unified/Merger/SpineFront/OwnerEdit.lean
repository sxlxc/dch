module
public import DCH.Unified.Merger.SpineFront.DisconnectRun
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.SpineFront
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront DisjointCoreWindow PerturbCmp Filter SpineCore
open TieBookWrapper (Heap Row Split Name volume)
open DCH.JoinDelete.Physical (Directory)
open scoped Classical

open Crossing ArchivePath Extract CutList
variable {root k : ℕ} {I J : Inputs} {K G : Finset Point} {u : Name} {b flip : Bool}
  {p : Point} {xs : List Point} {h f : Heap} {s : FrontMem} {D : Directory}

def ownerEditRoutine (flip : Bool) := Routine.seq (arg 19) (indexedEdit flip)
  (RegisterMap.program (disconnectAndDispose flip) extraPort)
def ownerWork (flip : Bool) (xs : List Point) := 69 + guardTime flip xs + 1 + disconnectCost
def ownerCost := guardCost + 70 + disconnectCost

def OffFrame (x : Data) (tab : IncidentTable) (w y : Heap) :=
  ∀ i, OffIndex x tab i → y.lookup i = w.lookup i

structure OwnerEdit (root : ℕ) (I J : Inputs) (K G : Finset Point) (u u' : Name)
    (b flip : Bool) (p : Point) (xs : List Point) (h f : Heap) (s t : FrontMem)
    (owned ext : Heap) (x data : Data) (a : Anchors) (lo hi : Loc)
    (rows : List (Bool × SiteData)) (l r : List ℕ) (vs : List Loc) : Prop where
  trace : ∃ v g row w tab y,
    GuardedEdit root I J K G u u' b flip p xs h f (frontBase s) (frontBase v)
      owned g x data a lo hi rows l r vs ∧
    Snapshot x lo a.pivot hi root (extraState v).reg ∧
    Blanked g w (effects x a.pivot flip tab (extraState v).reg (Crossing.jobs Crossing.slots)) ∧
    OffFrame x tab w y ∧
    RemovedSites x root row y ext (outside (archives x) (ids rows)) (Crossing.slots.map (extraState v).reg) ∧
    (frontBase t).reg = (frontBase v).reg ∧
    ∃ base old, ViewGraph x root base old tab ∧ SpineOverlay x old h ∧
      (extraState v).reg 9 = .ptr (tab a.pivot).addr
  split : Split t.heap owned (ext ∪ f)
  disjoint : ext.Disjoint f
  pins : SurvivingCutPins data ext
  model : Forecast x data I J K G b flip a lo hi xs vs
  patch : Nonempty (PhysMergerStep.PatchRows (data.lane b) lo hi flip b xs)
  names : ∀ q ∈ I.visible, q ≠ p → u' q = u q ∧ u' q ∈ ext
  saved : Saved (low (core (frontBase t))) h root l (ids rows) r
  head : t.reg (arg 1) = front (ids rows)
  queue : WindowQueue.Rows t.heap (rows.map Prod.snd)
  closed : ∀ z ∈ rows.map Prod.snd, ClosedSite x t.heap z
  released : ∀ z ∈ x.both, ∀ o ∈ z.owner, o ∈ damageOwners x lo a.pivot hi →
    ∀ i ∈ z.ids, i ∉ t.heap
  credit : ownerWork flip xs + archiveReserve (ext_plain x rows) +
    archiveReserve (rows.map Prod.snd) ≤ x.reserve + ownerCost * (1 + xs.length)

theorem owner_budget (flip : Bool) (xs : List Point) :
    ownerWork flip xs ≤ ownerCost * (1 + xs.length) := by
  unfold ownerWork ownerCost
  have := guard_bound flip xs
  nlinarith

set_option maxRecDepth 4096 in
theorem extra_preserves (s : FrontMem) (v : State) :
    (frontBase (RegisterMap.store extraPort s.reg v)).reg = (frontBase s).reg := by
  funext i
  exact RegisterMap.outside extraPort s.reg v.reg (i:=Fin.castAdd 124 i)
    (fun j => (extra_off i j).symm)

end DCH.Unified.Merger.SpineFront
