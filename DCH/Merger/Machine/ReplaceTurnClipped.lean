module

public import DCH.Merger.Machine.ReplaceTurnDirectory

/-! Traverse the stored shortcut extents and source spine to expose exactly the current clipped rows. Charge both the affine samples and the hull stack. Every effective extent owns a distinct input column. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace
open PointerMachine FingerTree.Code SourceSplice SharedHandle SharedHandle.Alignment SharedHandle.Creation BridgeCode TwoSource
open BridgeCode.Capture BridgeCode.RepairBatch BridgeCode.RayScan BridgeCode.CertificateDifference Overlay
open FiniteQueue (Ticket)
open CertificateEventDelta EqualityIndex Historical GuardIndex LostEquality Publish
open WorkingGuard Reestablish
open Cslib.Algorithms.Lean ClipAccess
open scoped Classical


variable {I : Inputs} {d : Bool} {p lo hi : Point} {L : List Point}
local notation "J" => I.replace d p L
local notation "S" => List.toFinset (Inputs.side I (!d))
local notation "V" => List.toFinset (Inputs.side I d)
local notation "T" => List.toFinset (Inputs.side J d)

namespace Switch
variable {h : Storage} {root : ℕ} {xs : List Cell} {u w : Cell}

open Startup Startup.Source
open Reclaim (Keeps)
variable {u : Layout} {q : Point} {c : Cell} {i j : ℕ}
local notation "N" => I.left.length+I.right.length

open CreateShortcuts

theorem extent_count {U : Finset Point} {H : Finset Shortcut} {rs : List CutGuard}
    (z : Extents U H rs) (live : ∀k∈H,k.effective U) :
    rs.length≤(UpperChain U).length := by
  have owned : ∀g∈rs,∃q∈UpperChain U,q.1∈Set.Icc g.lo g.hi := by
    intro g m
    obtain ⟨q,hq,below⟩ := live _ ((z.members _).mpr ⟨g,m,rfl⟩)
    rw [←z.geometry _ m]
    obtain ⟨y,le,hit⟩ := hq.1
    exact ⟨q,mem_upperChain.mpr hq,⟨y,below.le.trans le,hit⟩⟩
  choose! point hit col using owned
  have distinct : (rs.map point).Nodup := by
    change (rs.map point).Pairwise (·≠·)
    apply List.pairwise_map.mpr
    apply z.order.imp_of_mem
    intro g k mg mk lt eq
    have x := (col g mg).2
    rw [eq] at x
    exact lt.not_ge ((col k mk).1.trans x)
  have subset : (rs.map point).toFinset ⊆ (UpperChain U).toFinset := by
    intro q h
    obtain ⟨g,m,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp h)
    exact List.mem_toFinset.mpr (hit _ m)
  have length := (Finset.card_le_card subset).trans (List.toFinset_card_le _)
  rwa [List.toFinset_card_of_nodup distinct,List.length_map] at length

namespace Panel

variable {a : Panel I d}

def clipped (a : Panel I d) : TimeM ℕ (List Point) := do
  let xs := a.base.source d
  let rs := a.moving.store.ranges
  TimeM.tick (8*xs.length+8*rs.length+2)
  let out := materializeCuts rs (xs.map Cell.point)
  TimeM.tick (12*out.2+2)
  pure out.1

theorem Valid.clipped (ok : a.Valid) :
    a.clipped.ret=UpperChain (discretize V a.G) ∧
    a.clipped.ret.length≤6*(I.side d).length ∧ a.clipped.time≤208*(I.side d).length+4 := by
  let rs := a.moving.store.ranges
  obtain ⟨live,index,_⟩ := ok.moving.guard
  have guard := guards_of_extents rs a.G index.members
    (fun g m => (index.geometry g m).subset) (Set.Subset.rfl : upperClosure V ⊆ _)
  have num := extent_count index live
  obtain ⟨shape,work⟩ := materializeCuts_correct rs guard index.order index.separate
  have pts := ok.paths.primary.points d
  have len := congrArg List.length pts
  rw [List.length_map] at len
  have inp := pts.trans (ok.legal.side_canonical d)
  have size : (UpperChain V).length=(I.side d).length := congrArg List.length (ok.legal.side_canonical d).symm
  simp only [Panel.clipped,TimeM.ret_bind,TimeM.time_bind,TimeM.time_tick,TimeM.ret_pure,
    TimeM.time_pure,inp]
  refine ⟨shape,?_,by unfold rs at *;omega⟩
  let marks := (cutOwners rs (UpperChain V)).1
  have n : marks.length=(UpperChain V).length := by
    have z := (cutOwners_correct rs _ _ guard (upperChain_increasing _) index.order).1
    rw [←List.length_map (f:=MarkedVertex.p)]
    exact congrArg List.length z
  have cost := Scan.visits_le (allCutSamples marks)
  have ns := samples_length marks
  change (Scan.build (allCutSamples marks)).1.length≤_
  omega

end Panel

end Switch

end DCH.Merger.Physical.PaperReplace
