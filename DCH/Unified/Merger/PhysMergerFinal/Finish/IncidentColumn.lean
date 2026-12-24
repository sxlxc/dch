module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.IncidentTrace
public import DCH.Unified.Merger.PhysMergerFinal.Finish.CodecCross
import Mathlib.Tactic

/-! The column of each non-incident owner lies in the closed interval of the repaired strip. -/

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
variable {root : ℕ} {I J : Inputs} {K G : Finset Point} {u : Name} {b flip : Bool}
  {p : Point} {xs : List Point} {h f : Heap} {src out : Start.Memory} {mid : Start.CursorMem}
  {job : Start.Work root I J K G u b flip p xs h f src out}
open Start
open Start.Refinement (First RunMem Slots arena active)
open TwoPhaseEngine
open DisjointCoreTwoPhase (R_tp port saved)
open GuardWindowBridge.Schedule (Event)
variable {a : Start.Enclosed job mid} {target : RunMem} {elapsed : ℕ} {τ : Params}
  {N : ℕ} {events : List Event} {div : Heap}

open DisjointCoreTwoPhase
open GuardWindowBridge Schedule
open CertRefine.Seed (Contains)
variable {s y : DisjointCoreTwoPhase.State} {work : ℕ} {initial final : Refine.Scratch}
  {archive : Heap}

variable {first : First a target elapsed τ}

namespace Block
open Retiring
variable {r : Frame (3+N)}
  (q : Routed r y events div initial final s a elapsed work)



open DisjointCoreCreate Relabel
open ArchiveNames
namespace Assemble
variable {ctx : Context q} (c : Records q ctx) (ids : List ℕ) (g : Heap)
  (pre post : Bool → List SiteData) (rim : List Loc)
  {z : SiteData} {o : OwnerRec} {d : Bool} {k : Heap} {j : Job}


open SpineCore.Init SpineCore.Init.Cross
open Reverse (EventAt)
open Contact (firstNode lastNode)
open Ticket (Trace Stamped Mark)
open Set
variable {item : Event} {pt : Mark job τ} {ms : List (Mark job τ)}
  {east : Bool} {e : EventAt job τ}

open Launch (oldInner edited family)
open Overlay
variable {bs : List (SiteBand (oldInner job τ) (edited job τ) (family job τ))}
  {A : Inputs}

theorem Issued.joint (issued : Issued job τ j (east,e))
    (rep : Second.Repaired bs)
    (slope : ∃ v : EdgeEquality (edited job τ) (oldInner job τ) ∅,
      v.point = e.point ∧ Ticket.slopeOrder east e v) :
    ∃ d, ∃ w : Joint (painted τ J G) d, j.a.eval τ = w.e.l ∧ j.b.eval τ = w.i.r ∧
      w.e.point = e.point := by
  obtain ⟨ask,hit,a,b'⟩ := issued
  obtain ⟨v,same,sl⟩ := slope
  let w : EdgeEquality (oldInner job τ) (edited job τ) ∅ :=
    ⟨e.point,e.l,e.r,e.edge,e.along,e.column,by
      simpa [clippedRegion,upperHull] using (front_unchanged rep.geometry.cuts e.inner).mp e.facing⟩
  obtain ⟨l,r⟩ := Prod.mk.inj (Ticket.matching_edges v hit.facing (by rw [same];exact hit.along))
  rw [a,b']
  cases east
  · refine ⟨!b,?_⟩
    unfold Joint
    rw [Bool.not_not]
    exact ⟨⟨w,v,same,sl⟩,hit.left,r,rfl⟩
  exact ⟨b,⟨v,w,same.symm,sl⟩,l,hit.right,same⟩

theorem Issued.band (issued : Issued job τ j (east,e))
    (rep : Second.Repaired bs) (m : (east,e) ∈ bs.reverse.flatMap Ticket.ends) :
    ∃ d, ∃ w : Joint (painted τ J G) d, j.a.eval τ = w.e.l ∧ j.b.eval τ = w.i.r ∧
      w.e.point = e.point := by
  obtain ⟨v,same⟩ := Ticket.swap (e:=e) rep (Ticket.column_range rep.tiling m)
  exact issued.joint rep ⟨v,same,Ticket.order_of_end rep m same⟩

theorem same_left {u v : Bool} {w : Joint A u} {w' : Joint A v}
    (apart : Disjoint A.left.toFinset A.right.toFinset)
    (left : w.e.l = w'.e.l) : w.e.point.1 = w'.e.point.1 := by
  have s := upperVertices_subset _ w.e.edge.1
  rw [left] at s
  have eq : u = v := Codec.side_for apart s (upperVertices_subset _ w'.e.edge.1)
  subst v
  exact Turn.left_iff.mp left

theorem origin (pass : Passage first s y events div initial final work)
    (pad : TieBookWrapper.Padded J (painted τ J G)) (mj : j ∈ c.plan.jobs) (i : ℕ) :
    (∃ d z, Ticket.Incident job d z ∧ z.leftSrc = j.a ∧ z.rightSrc = j.b) ∨
      let o := Incident.owner (relabel q) (j.owner i)
      ∀ w : Joint (painted τ J G) o.left.side, Describes τ o o.left.side w →
        w.e.point.1 ∈ Icc (Reverse.history first).repaired.lo (Reverse.history first).repaired.hi := by
  rcases trace q c pass mj with old|⟨⟨d,e⟩,m,issued⟩
  · exact .inl old
  right
  intro o w desc
  obtain ⟨_,w',left,_,eq⟩ := Issued.band issued (Reverse.history first).repaired m
  rw [same_left (w':=w') pad.apart (desc.left.symm.trans left),eq]
  exact Ticket.column_range (Reverse.history first).repaired.tiling m

end Assemble
end Block
end DCH.Unified.Merger.PhysMergerFinal.Finish
