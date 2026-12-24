module

public import DCH.Merger.Machine.ReplaceStartActive

/-! The total functions in ArchiveRows interpret a sparse physical
table. They are only used as proof indices. The algorithm carries the
actual records in crossing order, including their two shell pointers. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace
open PointerMachine FingerTree.Code SourceSplice SharedHandle SharedHandle.Alignment SharedHandle.Creation BridgeCode TwoSource
open BridgeCode.Capture BridgeCode.RepairBatch BridgeCode.RayScan BridgeCode.CertificateDifference Overlay
open FiniteQueue (Ticket)
open CertificateEventDelta EqualityIndex Historical GuardIndex LostEquality Publish
open WorkingGuard Reestablish
open Cslib.Algorithms.Lean
open scoped Classical



namespace Startup

open Source
open Source.Layout (Crossing)
open Reclaim (Keeps)
namespace Catalog
variable {I : Inputs} {d g : Bool} {h k b : Storage} {i j : ℕ} {ids : List ℕ} {u : Layout}
  {addr : Tagged→ℕ} {cs : List Crossing} {c : Crossing} {q : Point} {dir : ℕ}

variable {rs : List Record} {r : Record} {z : Tagged} {m : Storage}

local notation "base_" => Anchor u I dir addr h
local notation "row_" => ArchiveRow h I u.owned u.room dir addr
local notation "stations_" => ((fun q => u.room q true) '' (I.points : Set Point))

/-- Interpretation of the records as a partial map. -/
def atPoint (rs : List Record) (q : Point) :=
  if x : ∃r∈rs,r.point=q then some x.choose else none

def ownerMap (rs : List Record) (q : Point) :=
  ((atPoint rs q).map Record.owner).getD ⟨0,0,0⟩

def faceMap (rs : List Record) (d : Bool) (q : Point) :=
  ((atPoint rs q).map (fun r => r.frontier d)).getD ⟨0,q.1,none⟩

local notation "ready_" => Active u I d dir addr h rs

theorem Records.hit (v : Records u I addr rs) (m : r∈rs) : atPoint rs r.point=some r := by
  unfold atPoint
  split
  next x => exact congrArg some (v.unique x.choose_spec.1 m x.choose_spec.2)
  next no => exact (no ⟨r,m,rfl⟩).elim

theorem Records.pair (v : Records u I addr rs) (m : r∈rs) : ownerMap rs r.point=r.owner := by
  rw [ownerMap,v.hit m]; rfl

theorem Records.face (v : Records u I addr rs) (m : r∈rs) (d : Bool) :
    faceMap rs d r.point=r.frontier d := by
  rw [faceMap,v.hit m];rfl

theorem columns (rs : List Record) (d : Bool) (q : Point) : (faceMap rs d q).column=q.1 := by
  unfold faceMap atPoint
  split
  next x => exact congrArg Prod.fst x.choose_spec.2
  · rfl

theorem Records.find (v : Records u I addr rs) (m : finiteTag q∈finiteTags I) :
    ∃r∈rs,r.point=q := by
  obtain ⟨r,mr,tag⟩ := v.present m
  exact ⟨r,mr,congrArg Tagged.point tag⟩

theorem Records.located (v : Records u I addr rs) (m : z∈finiteTags I) :
    (ownerMap rs z.point).publicId=addr z := by
  obtain ⟨r,mr,rfl⟩ := v.present m
  rw [show r.tag.point=r.point from rfl,v.pair mr]
  exact v.address _ mr

theorem Active.available (v : ready_) (m : z∈finiteTags I) :
    (ownerMap rs z.point).Active h ∧ ∀g,row_ ((ownerMap rs z.point).cell g) := by
  obtain ⟨r,mr,rfl⟩ := v.data.present m
  rw [show r.tag.point=r.point from rfl,v.data.pair mr]
  exact ⟨v.pairs r mr,fun g => v.private_ _ ((rows_of mr).2 g)⟩

theorem Active.face (v : ready_) (m : finiteTag q∈finiteTags I) :
    (faceMap rs d q).Stored h ∧ row_ (faceMap rs d q).addr ∧
      ∀e∈(faceMap rs d q).edge,e.1∈u.source d ∧ e.2∈u.source d := by
  obtain ⟨r,mr,rfl⟩ := v.data.find m
  rw [v.data.face mr d]
  refine ⟨v.faces r mr,v.private_ _ (rows_of mr).1,?_⟩
  intro e me
  have eq : r.event.edge d=e := Option.some.inj me
  rw [←eq]
  exact ⟨(v.data.across _ mr d).first,(v.data.across _ mr d).last⟩

theorem Records.facing (v : Records u I addr rs) {G : Finset Shortcut}
    (e : EdgeEquality (I.side (!d)).toFinset (I.side d).toFinset G)
    (m : finiteTag e.point∈finiteTags I) :
    Facing e (faceMap rs d e.point).pair := by
  obtain ⟨r,mr,same⟩ := v.find m
  rw [←same,v.face mr d]
  have edge := v.across r mr d
  change _ ∧ e.point.1∈Set.Ioo _ _
  rw [←same]
  exact ⟨edge.adj,edge.span⟩

end Catalog

end Startup

end DCH.Merger.Physical.PaperReplace
