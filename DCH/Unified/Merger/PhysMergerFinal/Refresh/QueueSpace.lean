module
public import DCH.Unified.Merger.PhysMergerFinal.Refresh.Queue
import Mathlib.Tactic

/-! The original lane bounds every retained payload. The live job is
charged once for its vertices and once for each possible split. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Start.Refresh
open PointerMachine HeapFrame DCH.Merger
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open TieBookWrapper (Heap Row Name Split volume)
open PerturbCmp PhysMergerStep Overlay Filter ColumnRay MergerBands TwoPhaseEngine
open DCH.JoinDelete.Physical (Directory)
open scoped Classical
open FingerTree24Mut (Step)
open DCH.Unified.JoinDelete (ifEq ifEq_true ifEq_false)
open SplitterFast (fastSplitter)
open Launch (oldInner oldOuter edited family End Scanned)
open CutList
open CertRefine.Seed (Contains)

variable {root : ℕ} {I J : Inputs} {K G : Finset Point} {u : Name} {b flip : Bool}
  {p : Point} {xs : List Point} {h f : Heap} {src out : Memory} {t : CursorMem}
  {w : Work root I J K G u b flip p xs h f src out} {z y : SiteData}
  {back : Bool} {s v : State} {τ : Params} {i : Fin 24} {n k : ℕ}
  {pre post : List SiteData}


open Launch (StampedAt Trail)
open ContactBand (Left Right Change)
open Refine (Job Straddles)
open OracleArray Set

variable {a : Enclosed w t} {g g' : Heap} {x : SiteData}
  {l r : End w τ} {c d : Current w τ}
  {e : EdgeEquality (oldInner w τ) (edited w τ) (family w τ)}

open Refine (Report Reports PreparedJobs occupancy Space ProbeReady fitsStorage probes)
open Mixed.Sweep (Item checked sites)
variable {S V T : Finset Point} {H : Finset Shortcut}
  {plans : List (Parcel S T H)} {bands : List (SiteBand S V H)}
  {plans₀ : List (Packet w τ)} {prior : List (Former w τ)} {j : Task w τ}

private theorem room {C n m k : ℕ} (positive : 0 < n)
    (occ : m ≤ 43*n) (count : k ≤ 17*n) :
    (6+C)*m + 6 + C*m + 9*k + 9 ≤ ((6+C)*1280 + C*1280 + 4623)*n := by
  rw [Nat.add_mul _ 4623,Nat.add_mul _ (C*1280),Nat.mul_assoc,Nat.mul_assoc C]
  have lo : m ≤ 1280*n := by omega
  have u := Nat.mul_le_mul_left (6+C) lo
  have v := Nat.mul_le_mul_left C lo
  omega

private theorem lane_length (x : Data) (d : Bool) : (x.lane d).length ≤ x.all.length := by
  rw [Data.all,List.length_append]
  cases d
  · exact Nat.le_add_right ..
  exact Nat.le_add_left ..

theorem Ready.length (ready : Ready a g τ j) :
    j.z.inner.length ≤ 8 * volume I := by
  obtain ⟨_,_,slab⟩ := w.post.slab
  exact ready.payload.inner.length_le.trans ((lane_length _ _).trans slab.logical.size)

theorem Ready.count (ready : Ready a g τ j) : probes [j] ≤ 17 * volume I := by
  have len := ready.length
  have pos : 0 < volume I := by unfold volume;omega
  have inner : (pendingVertices (oldInner w τ) j.a.point.1 j.d.point.1).card ≤
        j.z.inner.length :=
      Inward.payload_count (east:=true) (x:=j.a.point.1) (z:=j.d.point.1)
        (ready.pending.points.trans ready.pending.rows.points) (fun _ l r => ⟨l,r⟩)
  simp only [probes,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
      Refine.Job.budget,Refine.probeBudget]
  omega

theorem Ready.extra (ready : Ready a g τ j) :
    (Item.stationary j (occupancy [j] [])).extra ≤ itemRate * volume I := by
  have len := ready.length
  have count := ready.count
  have pos : 0 < volume I := by unfold volume;omega
  have occ : occupancy [j] [] ≤ 43 * volume I := by
    simp only [occupancy,List.map_cons,List.map_nil,List.append_nil,DisjointCore.slots,
      List.length_cons,List.length_nil,List.sum_cons,List.sum_nil]
    omega
  rw [Item.extra,Refine.peak,Finmap.keys_empty,Finset.card_empty,Nat.zero_add]
  exact room (C:=fastSplitter.C) (m:=occupancy [j] []) (n:=volume I) (k:=probes [j]) pos occ count

theorem Aligned.extra (al : Aligned a g τ prior plans₀) :
    ((plans₀.flatMap Parcel.items).map Item.extra).sum ≤ prior.length * (itemRate * volume I) := by
  induction al with
  | nil => simp
  | @cons band plan bs ps head tail ih =>
    have le : (plan.items.map Item.extra).sum ≤ itemRate * volume I := by
      cases plan with
      | reverse o => cases o <;> simp [Parcel.items,Item.extra]
      | probe j =>
        have r : Ready a g τ j := head.1
        simpa only [Parcel.items,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero]
          using r.extra
    rw [List.flatMap_cons,List.map_append,List.sum_append,List.length_cons,Nat.succ_mul,
      Nat.add_comm (bs.length * _)]
    exact Nat.add_le_add le ih

theorem Aligned.space (ctx : Stage2Input τ (frontSource w.post))
    (al : Aligned a g τ ctx.w.faces.part.live.bands plans₀) :
    ((plans₀.flatMap Parcel.items).map Item.extra).sum ≤ 24*itemRate*(volume I + xs.length) := by
  have small : ctx.w.faces.part.live.bands.length ≤ 24 := ctx.aligned.length_eq.trans_le ctx.small
  rw [Nat.mul_assoc]
  exact al.extra.trans (Nat.mul_le_mul small (Nat.mul_le_mul_left _ (Nat.le_add_right ..)))

end DCH.Unified.Merger.PhysMergerFinal.Start.Refresh
