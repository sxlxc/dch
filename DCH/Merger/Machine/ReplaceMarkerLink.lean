module

public import DCH.Merger.Machine.ReplaceMarkerBudget
public import DCH.Merger.Machine.ReplaceTableCall

/-! Identify both guard pointers and transfer the crossing index
through the shortcut changes without traversing unchanged records. -/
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

variable {book now : Spine.PinTables} {time : ℕ} {tape : ReversePatch.Tape}
  {newTags newFixed : Point → EdgeNames} {guide : Stations.Guide}


variable {ids next : Spine.Markers}
variable {k : Mem} {ll rr : ReversePatch.Links.Ref}
  {seeds : Spine.SeedFields}
  {arr : ColumnArray (UpperChain (discretize ((I.replace d p L).side d).toFinset u.G))}
  {input : StationInput} {outer : Router}

def IndexedArchive.labelled {X Y : Finset Point} {table : CandidateTable X} {other : CandidateTable Y}
    {K : Finset Shortcut} (a : IndexedArchive table other K) (ids : Spine.Markers) :=
  Spine.Labelled a.forward ids (publicEvent a.owners)

theorem RepairTrace.BothConnected.carry_labels
    (link : r.BothConnected edge tags store fixed sweep a updated)
    (new : Spine.Labelled r.slice.forward next (publicEvent a.owners)) :
    a.labelled next := by
  have keys := congrArg (List.filterMap crossingOf) link.stations.1
  have same : crossingPoints a.forward=crossingPoints r.slice.forward := by
    simpa only [Stations.keys,List.filterMap_map,crossingPoints,Function.comp_def] using keys
  intro q m
  rw [link.thread_data.2.2.2]
  exact new q (same ▸ m)

theorem RepairTrace.Checked.guard_addresses (check : r.Checked lo hi csp)
    (legal : LegalReplace I d p L) (resident : u.Resident s)
    (live : Spine.Resident g u.whole u.rev)
    (start : StartRead x.post u.whole u.nameAt r.clip u.search k r.slice.i r.slice.j arr)
    (first : Spine.Alias u.whole u.nameAt g (k.reg 60) ll)
    (last : Spine.Alias u.whole u.nameAt g (k.reg 61) rr)
    (same : Spine.SameSeeds u.whole u.nameAt u.book seeds)
    (found : (Spine.load g seeds u.book d u.ids (k.reg 60) (k.reg 61) ll rr lo hi).ret=some input)
    (ext : (readOutside u.book d u.ids (k.reg 60) (k.reg 61) lo hi).ret=some outer) :
    ll=Spine.address u.high.point r.slice.i ∧ rr=Spine.address u.high.point r.slice.j ∧
    (nearStations u.book d u.ids (.ptr (u.nameAt r.slice.i)) (.ptr (u.nameAt r.slice.j)) lo hi).ret=some input ∧
    (readOutside u.book d u.ids (.ptr (u.nameAt r.slice.i)) (.ptr (u.nameAt r.slice.j)) lo hi).ret=some outer ∧
    x.post.view.old∈upperVertices (S∪V : Finset Point) := by
  obtain ⟨fr⟩ := check.fringe
  have shown : x.post.view.old∈upperVertices (S∪V : Finset Point) := by
    simpa only [Finset.union_comm (I.side (!d)).toFinset (I.side d).toFinset,side_union,x.post.old]
      using mem_upperChain.mp legal.exposed
  have left := first.unambiguous (Spine.address u.high.point r.slice.i)
    ⟨_,(u.whole.index _).mp fr.first.record,start.first,rfl⟩
  have right := last.unambiguous (Spine.address u.high.point r.slice.j)
    ⟨_,(u.whole.index _).mp fr.last.record,start.last,rfl⟩
  rw [left,right,start.first,start.last,Spine.load_eq live fr shown resident.stations same] at found
  rw [start.first,start.last] at ext
  exact ⟨left,right,found,ext,shown⟩

end DCH.Merger.Physical.PaperReplace
