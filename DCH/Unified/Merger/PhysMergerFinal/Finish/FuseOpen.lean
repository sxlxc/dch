module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.FuseClosed
public import DCH.Unified.Merger.PhysMergerFinal.Finish.OpenLedger
public import DCH.Unified.Merger.PhysMergerFinal.Finish.OpenWings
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


open DCH.Merger.Physical.PaperReplace.EqualityIndex Reestablish
variable {view : SpliceView} {left right : Point} {read : GuardAccess}
  {other : CandidateTable T} {before : CandidateTable V}
  {core whole : List (HeldSegment S R other)}
  {low high : Option Point}
  {own : SpliceView.AnchorOwners view}
  {w : History.Guarded τ S V T H R us vs view left right own}
  {ps qs ms : List SiteData} {a₀ b₀ : Point} {ll rr : Bool} {c : SpineCore.Columns}

variable {editedRows outRows : List SiteData}

private theorem joined {α β : Type} {P : α → β → Prop} {xs ys : List α} {us vs : List β}
    (left : List.Forall₂ P xs us) (right : List.Forall₂ P ys vs) :
    List.Forall₂ P (xs ++ ys) (us ++ vs) := by
  induction left with
  | nil => exact right
  | cons head _ tail => exact .cons head tail

theorem returned_append {i k j : SiteEnd T S R}
    (one : Returned τ i k other ps) (two : Returned τ k j other qs) :
    Returned τ i j other (ps ++ qs) := by
  obtain ⟨a,f⟩ := one
  obtain ⟨b,g⟩ := two
  exact ⟨a.append b,by rw [stored_append];exact joined f g⟩

def Replacement (τ : Params) (a b : SiteEnd T S R) (other : CandidateTable T) (out : List SiteData) :=
  ∃ rs, Returned τ a b other rs ∧ List.Forall₂ GuardLift.Same rs out

theorem Replacement.append {i k j : SiteEnd T S R}
    (one : Replacement τ i k other ps) (two : Replacement τ k j other qs) :
    Replacement τ i j other (ps ++ qs) := by
  obtain ⟨_,src,same⟩ := one
  obtain ⟨_,src',same'⟩ := two
  exact ⟨_,returned_append src src',joined same same'⟩

/-- Physical results of the changed portions only. The interior scan's
edited rows are inserted between the two returns. -/
def ReturnedPieces (editedRows outRows : List SiteData) :
    {ll rr : Bool} → {low high : Option Point} → {ys zs : List SiteData} →
    {core whole : List (HeldSegment S R other)} →
    Choices τ S R before other a₀ b₀ ll rr low high ys zs core whole → Prop
  | _, _, _, _, _, _, _, _, .closed .. => outRows = editedRows
  | _, _, _, _, _, _, _, _, .left a e .. =>
      ∃ l, Replacement τ a.data.start (.equality e) other l ∧ outRows = l ++ editedRows
  | _, _, _, _, _, _, _, _, .right a e .. =>
      ∃ r, Replacement τ (.equality e) a.data.stop other r ∧ outRows = editedRows ++ r
  | _, _, _, _, _, _, _, _, .both a b e f .. =>
      ∃ l r, Replacement τ a.data.start (.equality e) other l ∧
        Replacement τ (.equality f) b.data.stop other r ∧ outRows = l ++ (editedRows ++ r)
  | _, _, _, _, _, _, _, _, .joined a b .. =>
      Replacement τ a.data.start b.data.stop other outRows

theorem ReturnedPieces.accepted
    {piece : Choices τ S R before other a₀ b₀ ll rr low high ps qs core whole}
    (ready : ReturnedPieces editedRows outRows piece)
    (same : List.Forall₂ GuardLift.Same ms editedRows) :
    ∃ rows, piece.Accepts ms rows ∧ List.Forall₂ GuardLift.Same rows outRows := by
  cases piece with
  | closed =>
    obtain rfl : outRows = editedRows := ready
    exact ⟨_,rfl,same⟩
  | left =>
    obtain ⟨_,⟨_,ok,l⟩,rfl⟩ := ready
    exact ⟨_,⟨_,ok,rfl⟩,joined l same⟩
  | right =>
    obtain ⟨_,⟨_,ok,r⟩,rfl⟩ := ready
    exact ⟨_,⟨_,ok,rfl⟩,joined same r⟩
  | both =>
    obtain ⟨_,_,⟨_,ok,l⟩,⟨_,ok',r⟩,rfl⟩ := ready
    exact ⟨_,⟨_,_,ok,ok',rfl⟩,joined l (joined same r)⟩
  | joined => exact ready

variable {r₀ : Block.Frame (3+N)} (q : Block.Routed r₀ y events div initial final s a elapsed work)
open Block

def Filled (us vs : List SiteData) (ll rr : Bool) (outRows : List SiteData) :=
  ∀ᶠ t in levels, ∀ (first : First a (Finish.middle r₀) elapsed t)
    (d : Passage first s y events div initial final work),
    Split d.result.heap (CrossingWire.eventHeap (emitted events)) q.selected.archive →
    ∀ (read : GuardAccess)
      (m : Second.Margin first.pass.ctx.toSlab (Reverse.bands first) d.result.op read)
      (plan : Plan d us vs m) (piece : plan.Batch),
      ll = Boundary.west first.pass.ctx.w ∧ rr = Boundary.east first.pass.ctx.w ∧
        ReturnedPieces q.pass.result.edit outRows piece
theorem rebuilt_open (old : Boundaries job.x)
    (edit : PerturbedEdit I K b p xs J G flip) (search : Bridge.Searches job events div)
    (cut : spine job.x = us ++ (job.rows.map Prod.snd ++ vs)) (filled : Filled q us vs ll rr outRows) :
    ∀ᶠ t in levels, ∃ first : First a (Finish.middle r₀) elapsed t,
      EnclosedSpan.Rebuilt (s:=s) (y:=y) (events:=events) (div:=div) (initial:=initial) (final:=final)
        (work:=work) first us vs ll rr q.pass.result.sta outRows := by
  obtain ⟨_,_,past⟩ := job.post.slab
  filter_upwards [q.selected.passages,filled,models past.logical,CutList.edit_stationary_iff edit]
    with t runs cases_ model fixed
  obtain ⟨first,d,sep⟩ := runs
  obtain ⟨_,⟨m⟩⟩ := Boundary.traced d
  obtain ⟨plan⟩ := Plan.exists first d model ((fixed (!b)).mpr rfl) cut m
  obtain ⟨piece⟩ := plan.choices
  obtain ⟨west,east,accepted⟩ := cases_ first d sep _ m plan piece
  obtain ⟨left,right⟩ := q.same_sites d edit search old
  obtain ⟨_,ok,same⟩ := accepted.accepted right
  exact ⟨first,d,_,m,plan,piece,_,ok,west,east,left,same⟩

end Fuse

end DCH.Unified.Merger.PhysMergerFinal.Finish
