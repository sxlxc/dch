module

public import DCH.Merger.Machine.ReplacePhaseAllowance
public import DCH.Merger.Machine.ReplaceSpineEntry
public import DCH.Merger.SearchSpineLoad

/-! The working guards and the subsequent seed traversal share exactly
the address interpretation of the two start registers. -/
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

variable {s : SourceImage I} {u : Slab I d} {reuse : Point→Option ℕ}
variable {x : Opened s u p L} {r : RepairTrace x} {csp handle : ℕ}
variable {edge : Fields} {tags : Point → EdgeNames}
variable {store : CutStore} {fixed : Point → EdgeNames} {sweep : Sweep} {N : Finset Shortcut}
variable {a : IndexedArchive u.table x.next N} {updated : CutStore} {g h : ReversePatch.Links.Store}

variable {k : Mem} {ll rr : ReversePatch.Links.Ref}
  {seeds : Spine.SeedFields} {guide : Stations.Guide}
  {arr : ColumnArray (UpperChain (discretize ((I.replace d p L).side d).toFinset u.G))}

def RepairTrace.ReadOn (_r : RepairTrace x) (lo hi : Point) (k : Mem)
    (g : ReversePatch.Links.Store) (ll rr : ReversePatch.Links.Ref) (seeds : Spine.SeedFields) :=
  (∃guide,u.search=some guide ∧ x.post.SpineRead u.whole u.nameAt guide g ll rr) ∧
  Spine.SameSeeds u.whole u.nameAt u.book seeds ∧
  Spine.load g seeds u.book d u.ids (k.reg 60) (k.reg 61) ll rr lo hi =
    nearStations u.book d u.ids (k.reg 60) (k.reg 61) lo hi

theorem RepairTrace.Checked.read_on (ok : r.Checked lo hi csp)
    (resident : u.Resident s) (live : Spine.Resident g u.whole u.rev)
    (legal : LegalReplace I d p L) (mode : u.search=some guide)
    (contact : SourceFace.Covered V u.G lo.1 hi.1)
    (start : StartRead x.post u.whole u.nameAt r.clip u.search k r.slice.i r.slice.j arr)
    (first : Spine.Alias u.whole u.nameAt g (k.reg 60) ll)
    (last : Spine.Alias u.whole u.nameAt g (k.reg 61) rr) :
    ∃seeds,r.ReadOn lo hi k g ll rr seeds := by
  obtain ⟨fr⟩ := ok.fringe
  have shown : x.post.view.old∈upperVertices (S∪V : Finset Point) := by
    simpa only [Finset.union_comm (I.side (!d)).toFinset (I.side d).toFinset,side_union,x.post.old]
      using mem_upperChain.mp legal.exposed
  have stored := resident.threads
  rw [mode] at stored start
  have ready : GuideReady (I:=I) (d:=d) guide u.whole u.nameAt (cells d s.A s.B) lo hi :=
    ⟨stored,SourceImage.points resident.bridge d,resident.inner,⟨_,resident.marks.extents⟩,contact⟩
  have read_ := start.on_spine ok.start.bracket fr legal ready live first last
  obtain ⟨fields,same⟩ := Spine.same_seeds u.whole u.nameAt u.book
  refine ⟨fields,⟨guide,mode,read_⟩,same,?_⟩
  have left := first.unambiguous (Spine.address u.high.point r.slice.i)
    ⟨_,(u.whole.index _).mp fr.first.record,start.first,rfl⟩
  have right := last.unambiguous (Spine.address u.high.point r.slice.j)
    ⟨_,(u.whole.index _).mp fr.last.record,start.last,rfl⟩
  rw [left,right,start.first,start.last]
  exact Spine.load_eq live fr shown resident.stations same

end DCH.Merger.Physical.PaperReplace
