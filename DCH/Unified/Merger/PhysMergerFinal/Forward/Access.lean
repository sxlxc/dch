module
public import DCH.Unified.Merger.PhysMergerFinal.Forward.Width
public import DCH.Unified.Merger.PhysMergerFinal.Forward.Resumed
public import DCH.Unified.Merger.PhysMergerFinal.Forward.Inspect
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Start.Forward
open PointerMachine HeapFrame DCH.Merger
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open TieBookWrapper (Heap Row Name Split volume)
open PerturbCmp PhysMergerStep Overlay Filter ColumnRay MergerBands TwoPhaseEngine
open scoped Classical
open Launch (oldInner edited family)
open Refine (LaneAccess Job Straddles occupancy probes)
open Mixed.Sweep (Item)
open Refresh (Packet Parcel Former Aligned Task)
open Cursor (along)

variable {root : ℕ} {I J : Inputs} {K G : Finset Point} {u : Name} {b flip : Bool}
  {p : Point} {xs : List Point} {h f : Heap} {src out : Start.Memory} {t : CursorMem}
  {w : Work root I J K G u b flip p xs h f src out} {τ : Params} {a : Enclosed w t}
  {g : Heap} {plans : List (Packet w τ)} {prior : List (Former w τ)} {j : Task w τ}

theorem available (surf : Ribbon.Surface w.data b w.ext τ (edited w τ) (Launch.family w τ)) (ready : Refresh.Ready a g τ j) :
    Available w.data (!b) w.ext τ g j (xs.length+104) := by
  obtain ⟨l,ml,r,mr,ptr,ptr',lo,hi⟩ := ready.straddles
  rw [Bool.not_not] at ml mr
  obtain ⟨p,q,y,rd,_⟩ := ready.payload.header
  have left : field g j.z.addr 7 = .ptr a.left.addr := by unfold field;rw [rd];rfl
  have right : field g j.z.addr 8 = .ptr a.right.addr := by unfold field;rw [rd];rfl
  have L := front_addr_injective w.post b ml a.west (Word.ptr.inj (ptr.symm.trans left))
  have R := front_addr_injective w.post b mr a.east (Word.ptr.inj (ptr'.symm.trans right))
  subst l r
  obtain ⟨ca,cb,len⟩ := width a surf
  obtain ⟨pre,eq,hd⟩ := bounds surf.lane a.west a.east ca cb
    (lo.trans (ready.pending.ordered.1.le.trans hi))
  have co := corridor surf (front_addr_injective w.post b) a.left a.right
  rw [eq] at len co
  unfold Available
  rw [Bool.not_not]
  refine ⟨_,_,co,by rw [hd]; exact left,right,⟨⟨_,?_,lo⟩,_,?_,hi⟩,by simpa using len⟩
  · rw [←hd];cases pre <;> rfl
  simp [full]

theorem ready (surf : Ribbon.Surface w.data b w.ext τ (edited w τ) (Launch.family w τ)) (al : Aligned a g τ prior plans) :
    ∀ i ∈ plans.flatMap Parcel.items, Ready w.data b τ w.ext g (xs.length+104) i := by
  induction al with
  | nil => simp
  | @cons band plan bs ps head tail ih =>
    intro i mi
    rw [List.flatMap_cons] at mi
    rcases List.mem_append.mp mi with m | m
    · cases plan with
      | reverse o =>
        cases o with
        | none => contradiction
        | some z =>
          obtain rfl := List.mem_singleton.mp m
          trivial
      | probe j =>
        obtain rfl := List.mem_singleton.mp m
        exact available surf (show Refresh.Ready a g τ j from head.1)
    exact ih _ m

end DCH.Unified.Merger.PhysMergerFinal.Start.Forward
