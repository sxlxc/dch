module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.OpenTwo
import Mathlib.Tactic

/-! Exact split positions and exposed endpoints for the two independent reverse sweeps. -/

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

structure LowSlot (τ : Params) (S : Finset Point) (R : Finset Shortcut)
    (src : CandidateTable V) (rows : CandidateTable T) (p : Point) (ys : List SiteData) where
  guard_ : EdgeEquality V S R
  key : guard_.point = p
  shield : PointCertificate V S R
  far : EdgeEquality T S R
  data : West τ src rows guard_ shield far ys

structure HighSlot (τ : Params) (S : Finset Point) (R : Finset Shortcut)
    (src : CandidateTable V) (rows : CandidateTable T) (p : Point) (ys : List SiteData) where
  guard_ : EdgeEquality V S R
  key : guard_.point = p
  shield : PointCertificate V S R
  far : EdgeEquality T S R
  data : East τ src rows guard_ shield far ys

variable {l₀ h₀ : Point} {zs : List SiteData}
  (a₁ : LowSlot τ S R before other l₀ ys)
  (a₂ : HighSlot τ S R before other h₀ zs)

def LowSlot.piece (z : NewEq) (new_ : HeldSites other a₁.data.start (.equality z)) : Br :=
  ⟨a₁.far,z,a₁.data.ext.append new_⟩

def HighSlot.piece (z : NewEq) (new_ : HeldSites other (.equality z) a₂.data.stop) : Br :=
  ⟨z,a₂.far,new_.append a₂.data.ext⟩

def LowSlot.bridge (new_ : HeldSites other a₁.data.start a₂.data.stop) : Br :=
  ⟨a₁.far,a₂.far,a₁.data.ext.append (new_.append a₂.data.ext)⟩

theorem append_cells {p q u r : NewEnd} (s : HeldSites other p q) (t : HeldSites other q u)
    (l : HeldSites other u r) : (s.append t).append l = s.append (t.append l) := by
  induction s with
  | done => rfl
  | step e _ ih => exact congrArg (HeldSites.step e) (ih t)

theorem left_piece (wing : ReverseWing view V T left right false)
    (key : m.b.point = l₀) (edge : m.b.l = left)
    (src : List.Forall₂ (History.Corresponds τ) (stored m.cells) ys)
    (run : OpenRead view read false m hit front cost) :
    ∃ (a : LowSlot τ S R before other l₀ ys) (z : NewEq), z.point = hit ∧
      ∃ cells, front = [a.piece z cells] := by
  cases run with
  | @left f g s t i u cells head old piece same kept _ _ _ _ _ side core repair build =>
    have bound : i.origin.1 ≤ left.1 := by
      rw [←edge]
      by_contra! lt
      exact ((show i.origin.1 < g.point.1 from old.valid.2.1.1).trans g.column.2).not_ge
        (g.edge.2.2.2 _ i.rays.vertex lt)
    obtain ⟨p,inside,rfl⟩ := west_plan wing src piece bound repair kept
    refine ⟨⟨g,key,i,t,p⟩,s,rfl,inside.append core,?_⟩
    simp only [LowSlot.piece,append_cells]

theorem right_piece (wing : ReverseWing view V T left right true)
    (key : m.a.point = h₀) (edge : m.a.r = right)
    (src : List.Forall₂ (History.Corresponds τ) (stored m.cells) ys)
    (run : OpenRead view read true m hit back cost) :
    ∃ (a : HighSlot τ S R before other h₀ ys) (z : NewEq), z.point = hit ∧
      ∃ cells, back = [a.piece z cells] := by
  cases run with
  | @right f g s t i u cells tail old piece same kept _ _ _ _ _ side core repair build =>
    have bound : right.1 ≤ i.origin.1 := by
      rw [←edge]
      exact f.edge.2.2.2 _ i.rays.vertex
        (f.column.1.trans (show f.point.1 < i.origin.1 from old.valid.2.1.1))
    obtain ⟨p,inside,rfl⟩ := east_plan wing src piece bound repair kept
    refine ⟨⟨f,key,i,t,p⟩,s,rfl,core.append inside,?_⟩
    simp only [HighSlot.piece,append_cells]

end EnclosedSpan

end DCH.Unified.Merger.PhysMergerFinal.Finish
