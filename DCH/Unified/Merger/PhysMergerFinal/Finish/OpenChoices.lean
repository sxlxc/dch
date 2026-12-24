module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.OpenJoin
import Mathlib.Tactic

/-! A complete classification by the physical open-end flags and available first and last contacts. -/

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
namespace EnclosedSpan
variable {S T V : Finset Point} {H R : Finset Shortcut} {tab : CandidateTable S}
  {l r : SiteEnd S V H} {i j : SiteEnd S T H}
  {d : Passage first s y events div initial final work}
  {us vs : List SiteData}

open DCH.Merger.Physical.PaperReplace.EqualityIndex Reestablish
variable {view : SpliceView} {left right : Point} {read : GuardAccess}
  {other : CandidateTable T} {before : CandidateTable V}
  {head : List (HeldSegment S R before)} {core whole : List (HeldSegment S R other)}
  {low high : Option Point} {cost : ℕ}
  {hist : List (Bool × SiteData)} {own : SpliceView.AnchorOwners view}
  {w : History.Guarded τ S V T H R us vs view left right own}

open Historical.ReverseWing
variable {a₀ b₀ : EdgeEquality V S R} {i₀ : PointCertificate V S R}
  {c₁ c₂ : EdgeEquality T S R} {u₀ : PointCertificate T S R}
  {ys : List SiteData}
local notation "OldEnd" => SiteEnd V S R
local notation "NewEnd" => SiteEnd T S R
local notation "OldEq" => EdgeEquality V S R
local notation "NewEq" => EdgeEquality T S R
local notation "OldPt" => PointCertificate V S R
local notation "NewPt" => PointCertificate T S R

open GuardIndex
local notation "Ar" => HeldSegment S R before
local notation "Br" => HeldSegment S R other
variable {m n : HeldSegment S R before} {hit : Point}
  {front back : List (HeldSegment S R other)}

variable {l₀ h₀ : Point} {zs : List SiteData}
local notation "Low" => LowSlot τ S R before other l₀
local notation "High" => HighSlot τ S R before other h₀

inductive Choices (τ : Params) (s : Finset Point) (k : Finset Shortcut)
    (src : CandidateTable V) (rows : CandidateTable T) (p q : Point) :
    Bool → Bool → Option Point → Option Point → List SiteData → List SiteData →
    List (HeldSegment s k rows) → List (HeldSegment s k rows) → Type
  | closed (l r : Option Point) (xs : List (HeldSegment s k rows)) : Choices τ s k src rows p q false false l r [] [] xs xs
  | left {ys : List SiteData} (a : LowSlot τ s k src rows p ys) (e : EdgeEquality T s k)
      (cells : HeldSites rows a.data.start (.equality e)) (r : Option Point) (xs : List (HeldSegment s k rows)) :
      Choices τ s k src rows p q true false (some e.point) r ys [] xs (a.piece e cells :: xs)
  | right {ys : List SiteData} (a : HighSlot τ s k src rows q ys) (e : EdgeEquality T s k)
      (cells : HeldSites rows (.equality e) a.data.stop) (l : Option Point) (xs : List (HeldSegment s k rows)) :
      Choices τ s k src rows p q false true l (some e.point) [] ys xs (xs ++ [a.piece e cells])
  | both {ys zs : List SiteData} (a : LowSlot τ s k src rows p ys) (b : HighSlot τ s k src rows q zs)
      (e f : EdgeEquality T s k)
      (one : HeldSites rows a.data.start (.equality e))
      (two : HeldSites rows (.equality f) b.data.stop) (xs : List (HeldSegment s k rows)) :
      Choices τ s k src rows p q true true (some e.point) (some f.point) ys zs xs
        (a.piece e one :: (xs ++ [b.piece f two]))
  | joined {ys zs : List SiteData} (a : LowSlot τ s k src rows p ys) (b : HighSlot τ s k src rows q zs)
      (cells : HeldSites rows a.data.start b.data.stop) :
      Choices τ s k src rows p q true true none none ys zs [] [a.bridge b cells]


variable {edge : Shell τ view w.faces.p.point w.faces.q.point w.pair.back.blocks whole core vs}

theorem alternatives (wing : Margins w hist edge)
    {initial target : List (HeldSegment S R other)}
    (run : BoundaryAction view read w.faces.p.point w.faces.q.point w.pair.back.blocks
      low high initial target cost) :
    Nonempty (Choices τ S R (storedRows (UpperChain V) rfl) other
      w.faces.p.point w.faces.q.point (Boundary.west w) (Boundary.east w)
      low high wing.pre wing.post initial target) := by
  have rev (b) : ReverseWing view V T left right b :=
    ⟨w.facts.valid,w.facts.west,w.facts.east⟩
  unfold Boundary.west Boundary.east
  cases run with
  | closed _ l r =>
    rw [l,r,wing.closed_left l,wing.closed_right r]
    exact ⟨.closed ..⟩
  | left _ l r m key ran =>
    obtain ⟨p,z,rfl,c,rfl⟩ := left_piece (rev false) key (Boundary.on_left _ key l).1
      (wing.left_block l m key) ran
    rw [l,r,wing.closed_right r]
    exact ⟨.left p z c _ _⟩
  | right _ l r m key ran =>
    obtain ⟨p,z,rfl,c,rfl⟩ := right_piece (rev true) key (Boundary.on_right _ key r).2
      (wing.right_block r m key) ran
    rw [l,r,wing.closed_left l]
    exact ⟨.right p z c _ _⟩
  | both _ l r ml mr kl kr one two =>
    obtain ⟨p,z,rfl,c,rfl⟩ := left_piece (rev false) kl (Boundary.on_left _ kl l).1
      (wing.left_block l ml kl) one
    obtain ⟨q,u,rfl,e,rfl⟩ := right_piece (rev true) kr (Boundary.on_right _ kr r).2
      (wing.right_block r mr kr) two
    rw [l,r]
    exact ⟨.both p q z u c e _⟩
  | joined l r ml mr kl kr ran =>
    obtain ⟨p,q,c,rfl⟩ := join_pieces rev kl (Boundary.on_left _ kl l).1 kr
      (Boundary.on_right _ kr r).2 (wing.left_block l ml kl) (wing.right_block r mr kr) ran
    rw [l,r]
    exact ⟨.joined p q c⟩

end EnclosedSpan

end DCH.Unified.Merger.PhysMergerFinal.Finish
