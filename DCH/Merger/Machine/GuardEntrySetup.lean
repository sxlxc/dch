module

public import DCH.Merger.Machine.GuardGuideRun
public import DCH.Merger.Machine.ReplaceEntryBracket

/-! Expose the three old source shells by two saved neighbour pointers and the pointer in the retiring public handle. The pre-edit interior condition accounts for the final outgoing edge. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace
open PointerMachine FingerTree.Code SourceSplice SharedHandle SharedHandle.Alignment SharedHandle.Creation BridgeCode TwoSource
open BridgeCode.Capture BridgeCode.RepairBatch BridgeCode.RayScan BridgeCode.CertificateDifference Overlay
open FiniteQueue (Ticket)
open CertificateEventDelta EqualityIndex Historical GuardIndex LostEquality Publish
open WorkingGuard Reestablish
open scoped Classical

variable {was : Storage} {t v : Mem} {I : Inputs} {d : Bool} {p : Point} {L : List Point} {root l r : ℕ}
  {A B : List Cell} {es : List Item} {xs : List Cell} {slots : Bool→Point→Bool→Option ℕ}
  {post : SplicePost was t I d p L root l r A B es xs slots} {prior room : Point→Bool→ℕ}
local notation "J" => I.replace d p L

variable {s : Mem} {dir : ℕ} {addr : Tagged→ℕ} {old : Ray→Option RayRow}
  {lost born : List Row} {ent : BridgeEntry post prior v room} {atlas : Atlas I (fun g => SharedHandle.Creation.cells g A B)}
local notation "before_" => BridgeImage was I root l r A B es prior dir addr old atlas

local notation "S" => List.toFinset (Inputs.side I (!d))
local notation "V" => List.toFinset (Inputs.side I d)
local notation "T" => List.toFinset (Inputs.side J d)
variable {G : Finset Shortcut} {table : CandidateTable (I.side (!d)).toFinset} {a b c e : SiteEnd (I.side (!d)).toFinset (I.side d).toFinset G}
  {whole : Sites table a b}
  {K : Finset Shortcut} {prevTab : CandidateTable (I.side d).toFinset}
  {rv : Opposite (K:=K) prevTab whole.bands}
local notation "Old" => SiteEnd S V G
local notation "U" => discretize T G
variable {ms : List MarkedVertex} {labels : List EdgeNames}
  {finger : Reestablish.Cursor (UpperChain (discretize (I.side d).toFinset G)) post.view.old.1}
  {nameAt : SiteEnd (I.side (!d)).toFinset (I.side d).toFinset G → ℕ}
  {nextTab : CandidateTable ((I.replace d p L).side d).toFinset}
  {back : ColumnArray (UpperChain ((I.replace d p L).side d).toFinset)}
  {leftAnchor rightAnchor : Point} {csp : ℕ}
local notation "clip_" => ClipEntry post v G ms labels finger
local notation "owns_" => ApplyShortcuts.Rep S V G ms
local notation "oldLabels_" => List.Forall₂ (NamesAt (cells d A B)) (UpperChain (discretize V G)) labels


open Stations ClipAccess Cslib.Algorithms.Lean
variable {guide : Guide} {ranges : List CutGuard} {mode : Option Guide}
local notation "bracket_" => Bracketed post whole nameAt leftAnchor rightAnchor

def SplicePost.rawLeft (post : SplicePost was t I d p L root l r A B es xs slots) :=
  post.guards.before.getLast?.getD post.guards.old

def SplicePost.rawRight (post : SplicePost was t I d p L root l r A B es xs slots) :=
  post.guards.after_.head?.getD post.guards.old

structure GuideReady (guide : Guide) (whole : Sites table a b) (nameAt : Old → ℕ)
    (chain : List Cell) (lo hi : Point) : Prop where
  valid : guide.Valid whole chain nameAt
  points : chain.map Cell.point=UpperChain V
  regions : InteriorDomain S V a.point b.point
  range : ∃ranges,CreateShortcuts.Extents V G ranges
  contact : SourceFace.Covered V G lo.1 hi.1

theorem Bracketed.triple (br : bracket_)
    (before : (cells d A B).map Cell.point=UpperChain V)
    (regions : InteriorDomain S V a.point b.point) :
    Triple (cells d A B) V post.rawLeft post.guards.old post.rawRight ∧
    t.reg 7=.ptr post.rawLeft.addr ∧ t.reg 8=.ptr post.rawRight.addr ∧
    post.rawLeft.point=leftAnchor ∧ post.rawRight.point=rightAnchor := by
  have low : post.guards.before.getLast?.map Cell.point=some leftAnchor :=
    (post.neighbors false).trans br.left
  have high : post.guards.after_.head?.map Cell.point=some rightAnchor :=
    (post.neighbors true).trans br.right
  obtain ⟨left,leftEq,rfl⟩ := Option.map_eq_some_iff.mp low
  obtain ⟨right,rightEq,rfl⟩ := Option.map_eq_some_iff.mp high
  obtain ⟨pre,cut⟩ := List.getLast?_eq_some_iff.mp leftEq
  obtain ⟨rest,back⟩ := List.head?_eq_some_iff.mp rightEq
  have shape : cells d A B=pre++left::post.guards.old::right::rest := by
    refine post.guards.source.trans ?_
    rw [cut,back,List.append_assoc];rfl
  have ord := source_order before
  rw [shape] at ord
  obtain ⟨ll,later⟩ := List.pairwise_cons.mp (List.pairwise_append.mp ord).2.1
  have l : a.point.1≤a.toRight.1 := by
    cases a with | equality => rfl | selected c => exact c.origin_mem.2
  have h : b.toLeft.1≤b.point.1 := by
    cases b with | equality => rfl | selected c => exact c.origin_mem.1
  have at_ := br.bracket
  simp only [SplicePost.rawLeft,SplicePost.rawRight,leftEq,rightEq,Option.getD_some]
  refine ⟨⟨before,⟨pre,_::right::rest,shape,rfl⟩,⟨pre++[left],right::rest,?_,rfl⟩,
    ll _ List.mem_cons_self,(List.pairwise_cons.mp later).1 _ List.mem_cons_self,
    fun z pos => (regions z ⟨l.trans (at_.1.trans pos.1),pos.2.trans (at_.2.trans h)⟩).2⟩,?_,?_,trivial,trivial⟩
  · refine shape.trans ?_
    rw [List.append_assoc];rfl
  · rw [post.ports.2.2.1,leftEq];rfl
  · rw [post.ports.2.2.2.1,rightEq];rfl

end DCH.Merger.Physical.PaperReplace
