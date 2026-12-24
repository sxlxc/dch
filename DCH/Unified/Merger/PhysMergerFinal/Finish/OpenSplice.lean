module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.OpenAlternatives
import Mathlib.Tactic

/-! The four possible combinations of open boundaries consume two old cells on each active side. -/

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

variable {l₀ h₀ : Point} {zs : List SiteData} {onL onR : Bool}
  {rows : List (HeldSegment S R other)} {ordinary : List SiteData}

/-- A replacement of an old left suffix and right prefix. The returned middle contains
the new archived cells only and excludes the unchanged outside rows. -/
structure Splice (τ : Params) (onL onR : Bool) (ys zs : List SiteData)
    (model : List (HeldSegment S R other)) (out : List SiteData) where
  before : List SiteData
  after : List SiteData
  low : List SiteData
  high : List SiteData
  sourceL : ys = before ++ low
  sourceR : zs = high ++ after
  countL : low.length = 2 * onL.toNat
  countR : high.length = 2 * onR.toNat
  actual : List (HeldSegment S R other)
  publish : Recast τ model actual (before ++ (out ++ after))

/-- The implementation chooses the physical rows and arbitrary internal subdivision
of the indicated interval. -/
def Returned (τ : Params) (p q : SiteEnd T S R) (other : CandidateTable T)
    (rows : List SiteData) :=
  ∃ cells : HeldSites other p q, List.Forall₂ (History.Corresponds τ) (stored cells) rows

def Choices.Accepts (body out : List SiteData) :
    {onL onR : Bool} → {low high : Option Point} → {ys zs : List SiteData} →
    {core whole : List (HeldSegment S R other)} →
    Choices τ S R before other l₀ h₀ onL onR low high ys zs core whole → Prop
  | _, _, _, _, _, _, _, _, .closed .. => out = body
  | _, _, _, _, _, _, _, _, .left a e .. =>
      ∃ l, Returned τ a.data.start (.equality e) other l ∧ out = l ++ body
  | _, _, _, _, _, _, _, _, .right a e .. =>
      ∃ r, Returned τ (.equality e) a.data.stop other r ∧ out = body ++ r
  | _, _, _, _, _, _, _, _, .both a b e f .. =>
      ∃ l r, Returned τ a.data.start (.equality e) other l ∧
        Returned τ (.equality f) b.data.stop other r ∧ out = l ++ (body ++ r)
  | _, _, _, _, _, _, _, _, .joined a b .. =>
      Returned τ a.data.start b.data.stop other out

theorem Choices.splice (ch : Choices τ S R before other l₀ h₀ onL onR low high ys zs core whole)
    (rest : Recast τ core rows ordinary) {out : List SiteData} (ok : ch.Accepts ordinary out) :
    Nonempty (Splice τ onL onR ys zs whole out) := by
  cases ch with
  | closed =>
    obtain rfl : out = ordinary := ok
    exact ⟨⟨[],[],[],[],rfl,rfl,rfl,rfl,rows,by simpa using rest⟩⟩
  | left a e model =>
    obtain ⟨l,⟨cells,match_⟩,rfl⟩ := ok
    let p := a.data
    refine ⟨⟨p.kept,[],[p.first,p.second],[],p.source,rfl,rfl,rfl,
      [a.piece e cells] ++ rows,?_⟩⟩
    simpa [p] using concatenate (a.install model cells match_) rest
  | right a e model =>
    obtain ⟨r,⟨cells,match_⟩,rfl⟩ := ok
    let p := a.data
    refine ⟨⟨[],p.kept,[],[p.first,p.second],rfl,p.source,rfl,rfl,
      rows ++ [a.piece e cells],?_⟩⟩
    simpa [p] using concatenate rest (a.install model cells match_)
  | both a b e f one two =>
    obtain ⟨l,r,⟨i,mi⟩,⟨j,mj⟩,rfl⟩ := ok
    let p := a.data
    let q := b.data
    refine ⟨⟨p.kept,q.kept,[p.first,p.second],[q.first,q.second],p.source,q.source,rfl,rfl,
      [a.piece e i] ++ (rows ++ [b.piece f j]),?_⟩⟩
    simpa [p,q] using concatenate (a.install one i mi) (concatenate rest (b.install two j mj))
  | joined a b model =>
    obtain ⟨cells,match_⟩ := ok
    let p := a.data
    let q := b.data
    refine ⟨⟨p.kept,q.kept,[p.first,p.second],[q.first,q.second],p.source,q.source,rfl,rfl,
      [a.bridge b cells],?_⟩⟩
    simpa [p,q] using a.installBoth b model cells match_

end EnclosedSpan

end DCH.Unified.Merger.PhysMergerFinal.Finish
