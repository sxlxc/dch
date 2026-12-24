module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.MixedShared
import Mathlib.Tactic

/-! A shared transverse crossing has an old owner with neither edited source edge. -/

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

open DisjointCoreCreate.Bridge (Consecutive)
variable {cols : Columns}

theorem described (m : Model τ A I job.x cols) (w : Joint A d) :
    ∃ o ∈ owners job.x, Describes τ o d w := by
  obtain ⟨_,_,_,_,live,_⟩ := job.post.indices
  cases d
  · exact Seek.opening_owner (b:=true) m live.graph w
  exact Seek.opening_owner (b:=false) m live.graph w

theorem old_sources (ctx : Stage2Input τ (frontSource job.post))
    (m : Model τ (painted τ I K) I job.x cols)
    (triples : NoThreeCollinear (oldOuter job τ ∪ edited job τ : Finset Point))
    (w : Joint (painted τ J G) d) (shared : w.e.point ∈ (painted τ I K).equalities) :
    ∃ o ∈ owners job.x, o.leftSrc.eval τ = w.e.l ∧
      o ∉ crossingOwners job.x job.lo job.a.pivot job.hi := by
  obtain ⟨l,r⟩ := old_pair ctx triples w shared
  have front := shared
  rw [Inputs.equalities_sides _ d] at front
  let v : Joint (painted τ I K) d := ⟨
    ⟨w.e.point,w.e.l,w.e.r,l,w.e.along,w.e.column,
      by simpa [clippedRegion,upperHull] using front.2⟩,
    ⟨w.i.point,w.i.l,w.i.r,r,w.i.along,w.i.column,
      by simpa [w.same,clippedRegion,upperHull] using front.1⟩,w.same,w.slope⟩
  obtain ⟨o,mo,desc⟩ := described m v
  have sl : o.leftSrc.eval τ = w.e.l := desc.left
  have sr : o.rightSrc.eval τ = w.i.r := desc.right
  obtain ⟨pre,tail,before,_⟩ := job.post.model.span
  have lo : Consecutive (job.x.lane b) job.lo job.a.pivot := ⟨pre,_,before⟩
  have hi : Consecutive (job.x.lane b) job.a.pivot job.hi :=
    ⟨pre ++ [job.lo],tail,by simpa using before⟩
  have chain := (m.cert.directions b).source.trans (m.pad.legal.side_canonical b)
  have west := lo.eval chain
  have east := hi.eval chain
  have absent : job.a.pivot.eval τ ∉ edited job τ := by
    rw [(same_edge west (ctx.fr.edit.old_left_link ctx.fr.left) (.inl rfl)).2]
    exact CutList.removed_absent ctx.fr.edit
  have lside {x} (h : o.leftSrc = x)
      (mx : x.eval τ ∈ upperVertices (oldOuter job τ)) : d = b := by
    have key := upperVertices_subset _ l.1
    rw [←sl,h] at key
    exact Codec.side_for m.pad.apart key (upperVertices_subset _ mx)
  have rside {x} (h : o.rightSrc = x)
      (mx : x.eval τ ∈ upperVertices (oldOuter job τ)) : (!d) = b := by
    have key := upperVertices_subset _ r.2.1
    rw [←sr,h] at key
    exact Codec.side_for m.pad.apart key (upperVertices_subset _ mx)
  have off₁ : o.leftSrc ≠ job.lo := fun eq => by
    have side := lside eq west.1
    have first := w.e.edge
    subst b
    have pair := same_edge west l (.inl (by rw [←sl,eq]))
    exact absent (pair.2 ▸ upperVertices_subset _ first.2.1)
  have off₂ : o.leftSrc ≠ job.a.pivot := fun eq => by
    have side := lside eq west.2.1
    have first := upperVertices_subset _ w.e.edge.1
    subst b
    rw [←sl,eq] at first
    exact absent first
  have off₃ : o.rightSrc ≠ job.a.pivot := fun eq => by
    have side := rside eq east.1
    have last := upperVertices_subset _ w.i.edge.2.1
    subst b
    rw [←sr,eq] at last
    exact absent last
  have off₄ : o.rightSrc ≠ job.hi := fun eq => by
    have side := rside eq east.2.1
    have last := w.i.edge
    subst b
    have pair := same_edge east r (.inr (by rw [←sr,eq]))
    exact absent (pair.1 ▸ upperVertices_subset _ last.1)
  exact ⟨o,mo,sl,by simp [crossingOwners,bySource,OwnerRec.src,off₁,off₂,off₃,off₄]⟩

end Assemble
end Block
end DCH.Unified.Merger.PhysMergerFinal.Finish
