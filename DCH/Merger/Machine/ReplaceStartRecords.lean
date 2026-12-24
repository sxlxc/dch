module

public import DCH.Merger.Machine.ReplaceStartPrivate

/-! A logical index for the sorted stream of allocated owners. Every
lookup in this interpretation is justified by a unique occurrence in
the stream. The construction itself traverses the stream sequentially. -/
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

def Record.tag (r : Record) := r.event.tag
def Record.point (r : Record) := r.tag.point

structure Records (u : Layout) (I : Inputs) (addr : Tagged→ℕ) (rs : List Record) : Prop where
  all_ : (rs.map Record.tag).toFinset=I.eventSet
  once : (rs.map Record.tag).Nodup
  finite : ∀r∈rs,r.tag=finiteTag r.point
  address : ∀r∈rs,r.event.id=addr r.tag
  across : ∀r∈rs,∀d,Matching.Across (I.side d).toFinset r.point (u.source d) (r.event.edge d)

theorem Prepared.records (p : Prepared h k d cs rs) (origin : u.Addresses I addr cs) :
    Records u I addr rs := by
  have tags : rs.map Record.tag=cs.map Crossing.tag := by
    rw [←p.events,List.map_map]
    rfl
  refine ⟨tags ▸ origin.all_,tags ▸ origin.once,?_,fun _ m => origin.stored _ (p.member m),
    fun _ m => origin.edges _ (p.member m)⟩
  intro r m
  have yes : r.tag.tag=.finite := origin.finite _ (p.member m)
  unfold Record.point
  cases e : r.tag with
  | mk v a => rw [e] at yes; exact congrArg (Tagged.mk v) yes

namespace Records
variable {w : Record}

theorem issued (p : Records u I addr rs) (m : r∈rs) : r.tag∈I.eventSet := by
  rw [←p.all_]
  exact List.mem_toFinset.mpr (List.mem_map_of_mem m)

theorem marked (p : Records u I addr rs) (m : r∈rs) : finiteTag r.point∈finiteTags I :=
  Finset.mem_filter.mpr ⟨p.finite _ m ▸ p.issued m,rfl⟩

theorem present (p : Records u I addr rs) (m : z∈finiteTags I) : ∃r∈rs,r.tag=z := by
  have mz := (Finset.mem_filter.mp m).1
  rw [←p.all_,List.mem_toFinset,List.mem_map] at mz
  exact mz

theorem unique (p : Records u I addr rs) (m : r∈rs) (n : w∈rs) (e : r.point=w.point) : r=w := by
  apply (List.nodup_map_iff_inj_on (List.Nodup.of_map _ p.once)).mp p.once _ m _ n
  rw [p.finite _ m,p.finite _ n,e]

theorem distinct (p : Records u I addr rs) (a : base_) : (rs.map fun r => r.event.id).Nodup := by
  apply (List.nodup_map_iff_inj_on (List.Nodup.of_map _ p.once)).mpr
  intro r m w n e
  apply p.unique m n
  have same := a.injective (p.issued m) (p.issued n)
    ((p.address _ m).symm.trans (e.trans (p.address _ n)))
  exact congrArg Tagged.point same

end Records

theorem separated {w : Record} (nd : (privateRows rs).Nodup) (m : r∈rs) (n : w∈rs)
    (one : i∈r.privateRows) (two : i∈w.privateRows) : r=w := by
  have sep := (List.nodup_flatMap.mp nd).2
  let _ : Std.Symm (fun a b : Record => List.Disjoint a.privateRows b.privateRows) :=
    ⟨fun _ _ x => x.symm⟩
  by_contra ne
  exact sep.forall m n ne one two

end Catalog

end Startup

end DCH.Merger.Physical.PaperReplace
