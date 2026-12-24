module

public import DCH.Merger.Machine.ReplaceLostRead
public import DCH.Merger.Machine.ReplaceDeltaDispatch
import Mathlib.Tactic

/-! Expose the two adjacent old source shells without access to an incidence directory. The words in the slot lemma are logical witnesses for guard selection. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace
open PointerMachine FingerTree.Code SourceSplice SharedHandle SharedHandle.Alignment SharedHandle.Creation BridgeCode TwoSource
open BridgeCode.Capture BridgeCode.RepairBatch BridgeCode.RayScan BridgeCode.CertificateDifference Overlay
open FiniteQueue (Ticket)
open CertificateEventDelta EqualityIndex Historical GuardIndex LostEquality Publish
open WorkingGuard Reestablish
open ReversePatch Cslib.Algorithms.Lean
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

variable {guide : Stations.Guide} {g : Links.Store} {ll rr : Links.Ref} {k : Mem}
  {part : whole.Local c e} {clip : ClipEntry post v G ms labels finger}
  {arr : ColumnArray (UpperChain (discretize ((I.replace d p L).side d).toFinset G))}



open Stations ClipAccess
variable {cache : Spine.Cache} {pins : Spine.PinTables}
local notation "access_" => GuideReady (I:=I) (d:=d) guide whole nameAt (cells d A B) leftAnchor rightAnchor


structure SplicePost.Region (post : SplicePost was t I d p L root l r A B es xs slots)
    (a b : SiteEnd (I.side (!d)).toFinset (I.side d).toFinset G)
    (lo hi : Point) : Prop where
  left : post.view.leftEnd=some lo
  right : post.view.rightEnd=some hi
  bracket : a.toRight.1≤lo.1 ∧ hi.1≤b.toLeft.1
  domain : ∀x∈Set.Icc a.point.1 b.point.1,InnerSpan (UpperChain S) x ∧ InnerSpan (UpperChain T) x

theorem InteriorEdit.region (input : InteriorEdit I d p leftAnchor rightAnchor G a b)
    (ok : I.Legal) (post : SplicePost was t I d p L root l r A B es xs slots)
    (dom : InteriorDomain S V a.point b.point) :
    SplicePost.Region post a b leftAnchor rightAnchor := by
  obtain ⟨left,right⟩ := input.anchors ok post
  exact ⟨left,right,input.bracket,fun x m => ⟨(dom _ m).1,inner_after post.valid left right (dom _ m).2⟩⟩

theorem SplicePost.Region.triple (br : SplicePost.Region post a b leftAnchor rightAnchor)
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


theorem witness_slot (right : Bool) (x : ℝ) (whole : Sites table a b)
    (nameAt : SiteEnd (I.side (!d)).toFinset (I.side d).toFinset G → ℕ) :
    ∃z,Slot right whole nameAt x z := by
  by_cases pos : x∈forwardZone S V G
  · exact ⟨.nil,fun _ => rfl,fun _ neg => (neg pos).elim⟩
  by_cases hit : ∃e : EdgeEquality S V G,Nearest (!right) whole.certs whole.equalities (.equality e) x
  · obtain ⟨e,near⟩ := hit
    refine ⟨.ptr (nameAt (.equality e)),fun h => (pos h).elim,?_⟩
    intro f _ other
    have eq := le_antisymm (other.2.2 _ near.1 near.2.1) (near.2.2 _ other.1 other.2.1)
    rw [equality_face,equality_face] at eq
    exact congrArg (fun z => Word.ptr (nameAt z)) (SiteEnd.column_injective (key_inj (!right) eq))
  exact ⟨.nil,fun _ => rfl,fun f _ near => (hit ⟨f,near⟩).elim⟩

end DCH.Merger.Physical.PaperReplace
