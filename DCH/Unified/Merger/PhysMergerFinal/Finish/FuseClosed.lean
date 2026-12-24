module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.FuseBoth
public import DCH.Unified.Merger.PhysMergerFinal.Finish.SurfaceSlice
public import DCH.Unified.Merger.PhysMergerFinal.Finish.FuseExecute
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


open PhysMergerStep Overlay Border Border.Sequence
open Historical Exchange ArchiveWindow
open Launch (edited oldInner)
open DisjointCoreCreate Relabel
open SpineCore.Init SpineCore.Init.Cross
set_option maxRecDepth 16384
namespace Fuse
open EnclosedSpan
variable {S T V : Finset Point} {H R : Finset Shortcut} {tab : CandidateTable S}
  {l r : SiteEnd S V H} {i j : SiteEnd S T H}
  {d : Passage first s y events div initial final work}
  {us vs : List SiteData}


open GuardIndex Reestablish
open Block

theorem both_false {before : CandidateTable V} {other : CandidateTable T}
    {core whole : List (HeldSegment S R other)} {a₀ b₀ : Point}
    {ll rr : Bool} {low high : Option Point}
    (piece : Choices τ S R before other a₀ b₀ ll rr low high us vs core whole)
    (west : ll = false) (east : rr = false) (body : List SiteData) :
    piece.Accepts body body := by
  cases piece <;> first | contradiction | exact rfl

variable {r₀ : Block.Frame (3+N)}
    (q : Block.Routed r₀ y events div initial final s a elapsed work)

theorem rebuilt_closed (old : Boundaries job.x)
    (edit : PerturbedEdit I K b p xs J G flip) (search : Bridge.Searches job events div)
    (cut : spine job.x = us ++ (job.rows.map Prod.snd ++ vs)) (closed : ClosedFaces job) :
    ∀ᶠ t in levels, ∃ first : First a (Finish.middle r₀) elapsed t,
      EnclosedSpan.Rebuilt (s:=s) (y:=y) (events:=events) (div:=div) (initial:=initial) (final:=final)
        (work:=work) first us vs false false q.pass.result.sta q.pass.result.edit := by
  obtain ⟨_,_,past⟩ := job.post.slab
  filter_upwards [q.selected.passages,closed,models past.logical,CutList.edit_stationary_iff edit]
    with t runs bounds model fixed
  obtain ⟨first,d,_⟩ := runs
  obtain ⟨_,⟨m⟩⟩ := Boundary.traced d
  obtain ⟨plan⟩ := Plan.exists first d model ((fixed (!b)).mpr rfl) cut m
  obtain ⟨lo,hi⟩ := EnclosedSpan.endpoints (first:=first) (bounds first.pass.ctx.toSlab first.pass.frontRows)
  obtain ⟨piece⟩ := plan.choices
  exact ⟨first,d,_,m,plan,piece,_,both_false piece lo hi _,lo.symm,hi.symm,q.same_sites d edit search old⟩

open Block.Assemble
variable {M : ℕ} {D : Directory} {k : ℕ} {r₁ : Block.Frame (Block.A (3072+M))}
  {q₀ : Block.Routed r₁ y events div initial final s a elapsed work}
  {c : Block.Records q₀}
  {g₀ g₁ : Heap} {rim : List Loc} {body : Block.Body q₀ c}

local notation "dest" => body.nextData (Outlook.side us) (Outlook.side vs) rim

theorem planned_closed (src_ : Block.Surface D k q₀ c)
    (cut : spine job.x = us ++ (job.rows.map Prod.snd ++ vs)) (closed : ClosedFaces job)
    (ov : SpineOverlay dest g₀ g₁)
    (seq : spine dest = (Block.slice q₀ us vs).full)
    (cross : ArchiveNames.Crossings dest) :
    ∀ᶠ t in levels, Planned t (painted t J G) job.x dest (jobs (Block.slice q₀ us vs).mid) := by
  refine planned job src_.edit cut _ ov (ps:=(Block.slice q₀ us vs).pre)
    (qs:=(Block.slice q₀ us vs).post) (by rw [seq,Slice.full,List.append_assoc]) cross
    (family q₀ c _ _ _ _ rim) (tags:=relabel q₀) ?_ ?_ ?_ ?_
    (rebuilt_closed q₀ src_.clean src_.edit src_.search cut closed)
  · change lane (!b) ((_ : List SiteData).map _) = _
    rw [Block.filter_map,src_.filter]
    simp [Assemble.fresh,plainSide,Indexing.refresh,sta]
  · change lane b ((_ : List SiteData).map _) = _
    rw [Block.filter_map,src_.filter]
    simp [Assemble.fresh,plainSide,Indexing.refresh,revised]
  · rw [Block.Body.nextData,Assemble.plain q₀ c _ _ _ _ _ body.alloc _ (Outlook.outside cut _)]
    simp [Assemble.stream,Assemble.fresh,plainSide,sta]
  rw [Block.Body.nextData,Assemble.plain q₀ c _ _ _ _ _ body.alloc _ (Outlook.outside cut _)]
  simp [Assemble.stream,Assemble.fresh,plainSide,revised,EnclosedSpan.previous,EnclosedSpan.following]

end Fuse

end DCH.Unified.Merger.PhysMergerFinal.Finish
