module

public import DCH.Merger.Machine.ReplaceDirectContact
public import DCH.Merger.Machine.ReplaceBlankCall
public import DCH.Merger.SearchSpineCacheBlank

import Mathlib.Tactic

/-! The empty decoder result certifies that one existing shortcut hides the whole edit. Only the newly created shell ports and the predecessor port are cleared. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace
open PointerMachine FingerTree.Code SourceSplice SharedHandle SharedHandle.Alignment SharedHandle.Creation BridgeCode TwoSource
open BridgeCode.Capture BridgeCode.RepairBatch BridgeCode.RayScan BridgeCode.CertificateDifference Overlay
open FiniteQueue (Ticket)
open CertificateEventDelta EqualityIndex Historical GuardIndex LostEquality Publish
open WorkingGuard Reestablish
open Cslib.Algorithms.Lean CreateShortcuts ReverseJobs
open ReversePatch
open scoped Classical


variable {I : Inputs} {d : Bool} {p lo hi : Point} {L : List Point}
local notation "J" => I.replace d p L
local notation "S" => List.toFinset (Inputs.side I (!d))
local notation "V" => List.toFinset (Inputs.side I d)
local notation "T" => List.toFinset (Inputs.side J d)


namespace Direct

variable {s : SourceImage I} {u : Slab I d} {reuse : Point→Option ℕ}
  {x : Opened s u p L} {csp handle : ℕ} {slice : RepairSlice x}

variable {cells_ : StorageView} {guide : Stations.Guide}
local notation "rep_" => Presented s u cells_ guide
local notation "hit_" => InteriorEdit I d p lo hi (Slab.G u) (Slab.low u) (Slab.high u)
local notation "contact_" => SourceFace.Covered V (Slab.G u) (Prod.fst lo) (Prod.fst hi)

open ClipAccess Opened
variable {edge : Fields} {ports front : SourceFace.Slots}
local notation "BlankAt" => SourceFace.Blank (SplicePost.view (Opened.post x)) V T (Slab.G u) (Slab.ranges u) lo hi
local notation "entry_" => Open x handle lo hi reuse
local notation "Back" edit:max => Opposite (K:=Slab.K u) (Opened.next x)
  (Sites.bands (SourceFace.Blank.sites edit (Slab.whole u)))
local notation "origSel_" => Sites.selected (Slab.whole u) ∪
  Finset.image PointCertificate.origin (Opposite.selections (Slab.rev u))

theorem Open.blank (ok : entry_) (resident : rep_)
    (legal : LegalReplace I d p L) (blank : ¬SourceFace.Covered V u.G lo.1 hi.1) : BlankAt :=
  ⟨x.post.valid,ok.region.left,ok.region.right,legal.shrinking,resident.marks.extents,blank⟩

theorem Open.decode_blank (ok : entry_) (resident : rep_)
    (fields : PortIndex (cells d s.A s.B) V u.G front) (edge : Fields) (edit : BlankAt) :
    x.v.reg 7=.ptr x.leftCell.addr ∧ x.v.reg 8=.ptr x.rightCell.addr ∧
    (x.localRead front edge).ret=none ∧ (x.localRead front edge).time≤624 := by
  obtain ⟨ent⟩ := ok.entry
  obtain ⟨tr,lp,rp,l,r⟩ := ok.region.triple (SourceImage.points resident.bridge d) resident.ready.domain
  refine ⟨(ent.ports 7 (by decide)).trans lp,(ent.ports 8 (by decide)).trans rp,?_,decode_cost ..⟩
  have missing : (ClipAccess.readOwners front edge x.leftCell x.post.guards.old x.rightCell).ret=none :=
    (tr.blank (edge:=edge) edit.index fields).mpr (by rw [l,r];exact edit.owner)
  simp only [localRead,decodeOwners,TimeM.ret_bind,TimeM.ret_pure,missing,Option.map_none]

theorem Presented.finite_fixed (edit : BlankAt) (resident : rep_) (legal : LegalReplace I d p L)
    (gp : GeneralPosition I.points) (gp' : GeneralPosition (J).points)
    (ex : exclusive I) (ex' : exclusive (J)) : finiteTags (J)=finiteTags I := by
  obtain ⟨_,ready⟩ := resident.bridge.ready
  obtain ⟨both,apart⟩ := input_geometry I d gp ex
  obtain ⟨newPos,newDis⟩ := input_geometry (J) d gp' ex'
  rw [fixed_source] at newPos newDis
  have cuts := resident.marks.geometry.localCut
  have fresh : ∀k∈u.G,k.Local (upperClosure S) (upperClosure T) :=
    fun k m => (cuts k m).shrink Set.Subset.rfl edit.shrinking
  ext z
  by_cases fin : z.tag=.finite
  · simp only [finiteTags,Finset.mem_filter,fin,and_true,finite_member ready.legal gp ex d fin,
      finite_member legal.result gp' ex' d fin,fixed_source]
    refine and_congr_right fun stat => ⟨fun now => ?_,fun was => ?_⟩
    · obtain ⟨e,h⟩ := finite_edge newPos newDis fresh stat now
      have off := edit.no_equal cuts (edit.original e)
      change e.point.1∉Set.Icc lo.1 hi.1 at off
      rw [h] at off
      exact (edit.valid.outside_graph (edit.outside off)).mpr now
    obtain ⟨e,h⟩ := finite_edge both apart cuts stat was
    have off := edit.no_equal cuts e
    rw [h] at off
    exact (edit.valid.outside_graph (edit.outside off)).mp was
  simp only [finiteTags,Finset.mem_filter,fin,and_false]

theorem Open.blank_shells (ok : entry_) (resident : rep_) :
    ShellEdit x.post.view V T (cells d s.A s.B) (x.post.chain d) x.leftCell x.rightCell x.xs ∧
    x.leftCell.point=lo ∧ x.rightCell.point=hi := by
  obtain ⟨ent⟩ := ok.entry
  have low : x.post.guards.before.getLast?.map Cell.point=some lo :=
    (x.post.neighbors false).trans ok.region.left
  have high : x.post.guards.after_.head?.map Cell.point=some hi :=
    (x.post.neighbors true).trans ok.region.right
  obtain ⟨left,leftEq,lc⟩ := Option.map_eq_some_iff.mp low
  obtain ⟨right,rightEq,rc⟩ := Option.map_eq_some_iff.mp high
  obtain ⟨pre,cut⟩ := List.getLast?_eq_some_iff.mp leftEq
  obtain ⟨rest,back⟩ := List.head?_eq_some_iff.mp rightEq
  have one : x.leftCell=left := by rw [leftCell,leftEq];rfl
  have two : x.rightCell=right := by rw [rightCell,rightEq];rfl
  rw [one,two]
  refine ⟨⟨SourceImage.points resident.bridge d,ent.scene.points d,⟨pre,rest,[x.post.guards.old],?_,?_⟩,
    x.post.valid,by rw [lc];exact ok.region.left,by rw [rc];exact ok.region.right⟩,lc,rc⟩
  · simp [x.post.guards.source,cut,back,List.append_assoc]
  · simp [SplicePost.chain,patched,cut,back,List.append_assoc]

theorem Open.blank_ports (ok : entry_) (resident : rep_) (edit : BlankAt)
    (fields : PortIndex (cells d s.A s.B) V u.G front) {tags : Point → EdgeNames}
    (labels : ∀p∈UpperChain (discretize V u.G),NamesAt (cells d s.A s.B) p (tags p)) :
    PortIndex (x.post.chain d) T u.G (x.clearBlank front).ret ∧
      (∀p∈UpperChain (discretize T u.G),NamesAt (x.post.chain d) p (tags p)) ∧
      (x.clearBlank front).time=8*L.length+9 := by
  obtain ⟨ent⟩ := ok.entry
  obtain ⟨sh,l,r⟩ := ok.blank_shells resident
  have off (q) (m : q∈ClippedChain T u.G) :
      q.1∉Set.Ico x.leftCell.point.1 x.rightCell.point.1 := by
    rw [l,r]
    exact fun hit => edit.blank ⟨q,edit.chain ▸ m,hit.1,hit.2.le⟩
  refine ⟨?_,?_,?_⟩
  · intro a b arc lt q
    exact (sh.cleared (ent.scene.sources d) fields arc lt q).trans
      ⟨And.left,fun h => ⟨h,off q h.1⟩⟩
  · intro q m a b arc pos
    have clip : q∈ClippedChain T u.G := by
      simpa only [mem_upperChain,upperVertices,discretize_exact,ClippedChain] using m
    have miss := mt (sh.bounds arc (pos.1.trans_lt pos.2)
      (q.1,edgeHeight a.point b.point q.1) ⟨pos,rfl⟩).mpr (off q clip)
    exact labels q (edit.discretized ▸ m) a b (sh.previous arc miss) pos
  · have len : x.xs.length=L.length := by
      simpa only [List.length_map] using congrArg List.length x.post.packetPoints
    rw [clearBlank,clear_time,List.length_cons,len]
    omega


end Direct

end DCH.Merger.Physical.PaperReplace
