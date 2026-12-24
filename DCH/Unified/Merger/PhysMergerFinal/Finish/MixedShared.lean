module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.MixedFlag
import Mathlib.Tactic

/-! A surviving interior contact determines the very same edge in the old edited chain. -/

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

open Overlay
open Codec.Source (Label)
variable {A B : Inputs} {u₁ v₁ a₁ : Point} {i n : ℕ}

variable {bs : List (SiteBand (Launch.oldInner job τ) (Launch.edited job τ) (Launch.family job τ))}
  {x₁ x₂ : ℝ} {m : Mark job τ} {it : Event} {ii : CrossingWire.Item}
open Launch (oldInner edited oldOuter family)

open Historical
variable {S V T : Finset Point}

theorem old_edge {e : EdgeEquality T S ∅} {w : EdgeEquality S T ∅}
    (eq : w.point = e.point) (front : e.point ∈ upperHull V)
    (gp : GeneralPosition (S ∪ V : Finset Point)) (apart : Disjoint S V)
    (shrink : upperClosure T ⊆ upperClosure V)
    (triples : NoThreeCollinear (V ∪ T : Finset Point)) :
    Adjacent (upperVertices V) e.l e.r := by
  let c : EdgeEquality S V ∅ := ⟨w.point,w.l,w.r,w.edge,w.along,w.column,
    by simpa [eq,clippedRegion,upperHull] using front⟩
  have ne : e.point ∉ V := by rw [←eq];exact Fixed.internal (e:=c) gp apart
  have span : InnerSpan (UpperChain V) e.point.1 := span_before shrink
    ⟨⟨_,mem_upperChain.mpr e.edge.1,e.column.1⟩,_,mem_upperChain.mpr e.edge.2.1,e.column.2⟩
  obtain ⟨a,ma,on_⟩ := ((upperHull_iff_graph_or_ray _).mp front).resolve_right
    (fun ray => ray.2.1 span)
  have shape := edge_shape (upperChain_increasing V) ma
  have left : a.l.1 < e.point.1 := lt_of_le_of_ne on_.1.1 fun same => by
    have hit : e.point = a.l := Prod.ext same.symm (on_.2.trans (by simp [←same,edgeHeight]))
    exact ne (hit ▸ upperVertices_subset _ (mem_upperChain.mp shape.1))
  have adj := SourceFace.adjacent ma (left.trans_le on_.1.2)
  have right : e.point.1 < a.r.1 := lt_of_le_of_ne on_.1.2 fun same => by
    have hit : e.point = a.r := Prod.ext same (on_.2.trans (by
      rw [same];exact (Compare.on_line adj.2.2.1 (right_mem_segment ℝ a.l a.r)).symm))
    exact ne (hit ▸ upperVertices_subset _ adj.2.1)
  have along := openSegment_subset_segment ℝ _ _ (mem_openSegment_of_edgeHeight left right on_.2)
  have now := Fixed.retain triples shrink adj along ne e.inner
  obtain ⟨l,r⟩ := at_column now (e:=e) ⟨left.le,right.le⟩
  rw [←l,←r];exact adj

theorem old_pair (ctx : Stage2Input τ (frontSource job.post))
    (triples : NoThreeCollinear (oldOuter job τ ∪ edited job τ : Finset Point))
    (w : Joint (painted τ J G) d) (shared : w.e.point ∈ (painted τ I K).equalities) :
    Adjacent (upperVertices ((painted τ I K).side d).toFinset) w.e.l w.e.r ∧
    Adjacent (upperVertices ((painted τ I K).side (!d)).toFinset) w.i.l w.i.r := by
  have same : ((painted τ I K).side (!b)).toFinset = ((painted τ J G).side (!b)).toFinset :=
    Ticket.unchanged ctx
  rw [Inputs.equalities_sides _ b] at shared
  by_cases eq : d = b
  · subst d
    rw [same]
    exact ⟨old_edge w.same shared.1 ctx.fr.oldGP ctx.fr.oldDis ctx.fr.shrink triples,w.i.edge⟩
  have side : d = !b := by cases d <;> cases b <;> first | rfl | contradiction
  subst d
  rw [same]
  refine ⟨w.e.edge,?_⟩
  cases b <;> exact old_edge w.same.symm (w.same.symm ▸ shared.1)
    ctx.fr.oldGP ctx.fr.oldDis ctx.fr.shrink triples

end Assemble
end Block
end DCH.Unified.Merger.PhysMergerFinal.Finish
