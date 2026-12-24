module

public import DCH.Merger.Machine.ReplaceGuardCharge

/-! Logical views of the fields at addressed vertices. The run reads its three marks with the local shell decoder. No scan of these lists is part of a call. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace
open PointerMachine FingerTree.Code SourceSplice SharedHandle SharedHandle.Alignment SharedHandle.Creation BridgeCode TwoSource
open BridgeCode.Capture BridgeCode.RepairBatch BridgeCode.RayScan BridgeCode.CertificateDifference Overlay
open FiniteQueue (Ticket)
open CertificateEventDelta EqualityIndex Historical GuardIndex LostEquality Publish
open WorkingGuard Reestablish
open Cslib.Algorithms.Lean CreateShortcuts
open ReverseJobs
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

open ClipAccess
variable {img : SourceImage (I.replace d p L)} {newTags newFixed : Point → EdgeNames}

variable {a : IndexedArchive u.table x.next N} {updated : CutStore} {initial : Point → EdgeNames}

variable {ports : SourceFace.Slots}

variable {X : Finset Point} {table : CandidateTable X} {other : CandidateTable (I.side d).toFinset}
  {K : Finset Shortcut} {start : ℕ} {selected : Point → ℕ}
  {sta : EdgeTape (UpperChain X) EdgeLabels} {archive : IndexedArchive table other K}

open Stations
variable {book : StationStore} {idx : Seeds}
local notation "oldNames" => Stations.directory d u.selected u.owners u.faces
local notation "nextNames" => Stations.directory d u.selected a.owners a.faces

variable {front : SourceFace.Slots} {call : TimeM ℕ StationStore}

open Set
variable {old now : GuideFields} {stamp : TimeM ℕ GuideFields} {cached : Stations.Guide}
local notation "lc" => Prod.fst (SiteEnd.point (RepairSlice.i (ExecutionBundle.slice r)))
local notation "rc" => Prod.fst (SiteEnd.point (RepairSlice.j (ExecutionBundle.slice r)))

variable {newFront newPorts : SourceFace.Slots}

theorem extent_handles {H : Finset Shortcut} {ranges : List CutGuard}
    (index : Extents X H ranges) : ∃get,ShortcutExtentRepair.Addressed ranges get := by
  let fetch (k : Shortcut) := if h : ∃g∈ranges,g.cut=k then h.choose else CutGuard.fromVertices k
  refine ⟨fetch,?_⟩
  intro g m
  have has : ∃v∈ranges,v.cut=g.cut := ⟨g,m,rfl⟩
  have h := has.choose_spec
  have same := index.geometry has.choose h.1
  rw [h.2,index.geometry _ m] at same
  have left : g.lo∈Icc has.choose.lo has.choose.hi := same ▸ (show g.lo∈Icc g.lo g.hi from ⟨le_rfl,g.width⟩)
  unfold fetch
  simp only [has,↓reduceDIte]
  rcases ordered_alternatives index.order h.1 m with eq|lt|lt
  · exact eq
  · exact (lt.not_ge left.2).elim
  · exact (lt.not_ge (left.1.trans g.width)).elim

theorem mark_view {H : Finset Shortcut} {ms : List MarkedVertex}
    (linked : s.links) (marks : ApplyShortcuts.Rep X V H ms) :
    ∃mark,MarkTable (cells d s.A s.B) ms mark := by
  obtain ⟨_,ready⟩ := linked.ready
  have nd : ((cells d s.A s.B).map Cell.addr).Nodup := by
    cases d <;> first | exact ready.roots.leftSource.unique.tail | exact ready.roots.rightSource.unique.tail
  have forAddr (i : ℕ) : ∃v : Option MarkedVertex,
      ∀c∈cells d s.A s.B,c.addr=i → ∃z∈ms,v=some z ∧ z.p=c.point := by
    by_cases h : ∃c∈cells d s.A s.B,c.addr=i
    · obtain ⟨c,m,rfl⟩ := h
      have point : c.point∈ms.map MarkedVertex.p := by
        rw [marks.points,←SourceImage.points linked d]
        exact List.mem_map_of_mem m
      obtain ⟨z,mz,eq⟩ := List.mem_map.mp point
      refine ⟨some z,?_⟩
      intro b mb eb
      rw [List.inj_on_of_nodup_map nd mb m eb]
      exact ⟨z,mz,rfl,eq⟩
    exact ⟨none,fun c m eq => (h ⟨c,m,eq⟩).elim⟩
  choose mark ok using forAddr
  exact ⟨mark,fun c m => ok _ _ m rfl⟩

theorem IndexedArchive.Rep.views
    (ok : archive.Rep (d:=d) s start selected) :
    ∃ms get mark,ApplyShortcuts.AddressIndex X V archive.G ms archive.ranges get ∧
      MarkTable (cells d s.A s.B) ms mark := by
  obtain ⟨get,handles⟩ := extent_handles ok.index
  have marks := (@Extents.mark X V _ _ ok.index (UpperChain V) rfl
    (fun k m => ⟨ok.active k m,ok.housed.cuts k m⟩) ok.apart).1
  obtain ⟨mark,hit⟩ := mark_view ok.housed.links marks
  exact ⟨_,get,mark,⟨marks,ok.index,handles⟩,hit⟩

end DCH.Merger.Physical.PaperReplace
