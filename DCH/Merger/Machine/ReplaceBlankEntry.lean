module

public import DCH.Merger.Machine.ReplaceCabinetCall
public import DCH.Merger.BlankReverse

/-! The six source slots implement the branch test before guard location. A blank edit preserves every finite equality and skips both reestablishment phases. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace
open PointerMachine FingerTree.Code SourceSplice SharedHandle SharedHandle.Alignment SharedHandle.Creation BridgeCode TwoSource
open BridgeCode.Capture BridgeCode.RepairBatch BridgeCode.RayScan BridgeCode.CertificateDifference Overlay
open FiniteQueue (Ticket)
open CertificateEventDelta EqualityIndex Historical GuardIndex LostEquality Publish
open WorkingGuard Reestablish
open Cslib.Algorithms.Lean CreateShortcuts ReverseJobs ClipAccess Stations
open scoped Classical


variable {I : Inputs} {d : Bool} {p lo hi : Point} {L : List Point}
local notation "J" => I.replace d p L
local notation "S" => List.toFinset (Inputs.side I (!d))
local notation "V" => List.toFinset (Inputs.side I d)
local notation "T" => List.toFinset (Inputs.side J d)

variable {s : SourceImage I} {u : Slab I d} {reuse : Point→Option ℕ}
variable {x : Opened s u p L} {r : RepairTrace x} {csp handle : ℕ}

variable {edge : Fields} {ports front : SourceFace.Slots}
local notation "BlankAt" => SourceFace.Blank (SplicePost.view (Opened.post x)) V T (Slab.G u) (Slab.ranges u) lo hi

theorem Opened.Checked.blank (ok : x.Checked lo hi) (resident : u.Resident s)
    (legal : LegalReplace I d p L) (blank : ¬SourceFace.Covered V u.G lo.1 hi.1) : BlankAt :=
  ⟨x.post.valid,ok.bracket.left,ok.bracket.right,legal.shrinking,resident.marks.extents,blank⟩

theorem Opened.Checked.decode_blank (ok : x.Checked lo hi) (resident : u.Resident s)
    (fields : PortIndex (cells d s.A s.B) V u.G front) (edge : Fields) (edit : BlankAt) :
    x.v.reg 7=.ptr x.leftCell.addr ∧ x.v.reg 8=.ptr x.rightCell.addr ∧
    (x.localRead front edge).ret=none ∧ (x.localRead front edge).time≤624 := by
  obtain ⟨ent⟩ := ok.entry
  obtain ⟨tr,lp,rp,l,r⟩ := ok.bracket.triple (SourceImage.points resident.bridge d) resident.inner
  refine ⟨(ent.ports 7 (by decide)).trans lp,(ent.ports 8 (by decide)).trans rp,?_,decode_cost ..⟩
  have missing : (ClipAccess.readOwners front edge x.leftCell x.post.guards.old x.rightCell).ret=none :=
    (tr.blank (edge:=edge) edit.index fields).mpr (by rw [l,r];exact edit.owner)
  simp only [localRead,decodeOwners,TimeM.ret_bind,TimeM.ret_pure,missing,Option.map_none]

theorem fixed_source (I : Inputs) (d : Bool) (p : Point) (L : List Point) :
    ((I.replace d p L).side (!d)).toFinset=(I.side (!d)).toFinset := by cases d <;> rfl

theorem Opened.finite_fixed (edit : BlankAt) (resident : u.Resident s) (legal : LegalReplace I d p L)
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

end DCH.Merger.Physical.PaperReplace
