module

public import DCH.Hull.ChartSlotWireCacheFrame
public import DCH.Hull.ChartSlotVerticalProtected
public import DCH.Hull.ChartSlotWirePaths
import Mathlib.Tactic

/-! Physical postconditions that can be renamed when packing the heap. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Wire
open PointerMachine HeapFrame JoinDelete.Physical
open Merger.Physical (Extends)
open Merger.Physical.BridgeCode (Script Atom ops assign)
open Merger.Physical.SourceSplice (setField set_keys set_read Thread)
open scoped Classical


variable {H K J : Rows 9} {s t u : Machine} {L R A B X Y Z : List Vertex}
  {x y : Vertex} {d : JoinDelete.Physical.Directory} {i j k n : ℕ} {side : Bool}

open Descent (Protected)
open Merger.Physical (Cell)
variable {S T : Finset Point} {l r child leaf root dir : ℕ}
  {base node : ℕ}


open Merger.Physical.SharedHandle.Alignment (Item addresses locate)
open JoinDelete (inputsAt)
variable {I : Merger.Inputs} {regs : FingerTree.Code.Registers}

/-- The source tables stored by a completed call. The creation trace remains in
`Wired`, since the trace has the allocator's original register names. -/
structure SourcesAt (K : Rows 9) (I : Merger.Inputs) (dir : ℕ) where
  regs : FingerTree.Code.Registers
  l : ℕ
  r : ℕ
  a : List Cell
  b : List Cell
  entries : List Item
  ready : Merger.Physical.SharedHandle.Creation.Ready ⟨regs,K⟩ I dir l r a b entries
  hidden : ∀p∈I.points,p∉I.visible → word K (locate entries p) 5=some .nil

theorem handle_mem {m : FingerTree.Code.Memory} {es : List Item} {p : Point}
    (old : Merger.Physical.SharedHandle.Creation.Ready m I dir l r A B es)
    (hp : p∈I.points) : ∃e∈es,e.group.primary.point=p ∧ locate es p=e.addr := by
  obtain ⟨s,hs⟩ : ∃s,p∈I.side s := (Finset.mem_union.mp hp).elim
    (fun h => ⟨false,List.mem_toFinset.mp h⟩) (fun h => ⟨true,List.mem_toFinset.mp h⟩)
  obtain ⟨v,hv,rfl⟩ := old.find hs
  obtain ⟨e,he,_,pt,addr⟩ := old.members hv
  exact ⟨e,he,pt.symm,addr⟩

namespace SourcesAt
variable (c : SourcesAt K I dir)

def retained : FingerTree.Code.Memory := ⟨c.regs,K⟩
def rows : List ℕ := [dir,c.l,c.r]++addresses c.a c.b++c.entries.map Item.addr

theorem rows_live {i} (hi : i∈c.rows) : i∈K.keys := by
  simp only [rows,List.mem_append] at hi
  rcases hi with (hdr|src)|handles
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at hdr
    rcases hdr with rfl|rfl|rfl
    · exact Finmap.mem_of_lookup_eq_some (FingerTree.Code.fetch c.ready.roots.leftHeader).choose_spec.1
    · exact Finmap.mem_of_lookup_eq_some (FingerTree.Code.fetch c.ready.roots.leftSource.forward.1).choose_spec.1
    · exact Finmap.mem_of_lookup_eq_some (FingerTree.Code.fetch c.ready.roots.rightSource.forward.1).choose_spec.1
  · simp only [addresses,List.map_append,List.mem_append] at src
    exact src.elim (c.ready.roots.leftSource.cells.live i) (c.ready.roots.rightSource.cells.live i)
  · obtain ⟨e,he,rfl⟩ := List.mem_map.mp handles
    exact Finmap.mem_of_lookup_eq_some (FingerTree.Code.fetch (c.ready.refs e he).2.2.1).choose_spec.1

end SourcesAt

/-- The resident fork stores two output lists, two private input directories and
downward links. It does not depend on the allocator's choice of fresh names. -/
structure Image (H K : Rows 9) (d : JoinDelete.Physical.Directory) (S T : Finset Point)
    (A B : List Vertex) (l r child leaf root : ℕ) where
  childDir : ℕ
  topDir : ℕ
  lower : List Cell
  upper : List Cell
  lowerLevel : JoinLevel.Root K child childDir l r lower
  parent : JoinLevel.Root K root topDir child leaf upper
  extractor : JoinFork.EmptyLeaf K leaf
  lowerHull : JoinVisibility.HullList d K (S∪T) lower
  upperHull : JoinVisibility.HullList d K (S∪T) upper
  lowerCache : SourcesAt K (inputsAt false S T) childDir
  upperCache : SourcesAt K (inputsAt false (S∪T) ∅) topDir
  ownsNodes : [root,child,leaf].Nodup ∧ ∀ i∈[root,child,leaf],i∉H.keys
  disjointLevels : (lower.map Cell.addr).Disjoint (upper.map Cell.addr)
  headerApart : [root,child,leaf].Disjoint ((lower++upper).map Cell.addr)
  cacheApart : (lowerCache.rows++upperCache.rows).Disjoint ((lower++upper).map Cell.addr)
  cacheSeparate : lowerCache.rows.Disjoint upperCache.rows
  lowerCopy : (lowerCache.a++lowerCache.b).map Cell.base=(A++B).map Cell.base
  upperCopy : (upperCache.a++upperCache.b).map Cell.base=lower.map Cell.base
  low : ∀y∈lower,Matched K (pair A B) y ∧ word K y.addr 2=some (.ptr child)
  high : ∀y∈upper,Matched K (pair lower []) y ∧ word K y.addr 2=some (.ptr root)
  lowAddress : ∀y∈lower,Published K y.point child y.addr (locate lowerCache.entries y.point) childDir
  highAddress : ∀y∈upper,Published K y.point root y.addr (locate upperCache.entries y.point) topDir

namespace Image
variable (q : Image H K d S T A B l r child leaf root)

def ownedRows := [root,child,leaf]++(q.lowerCache.rows++q.upperCache.rows)++
  (q.lower++q.upper).map Cell.addr

theorem location_low (hy : y∈q.lower) :
    Published K y.point child y.addr (locate q.lowerCache.entries y.point) q.childDir :=
  q.lowAddress _ hy

theorem location_high (hy : y∈q.upper) :
    Published K y.point root y.addr (locate q.upperCache.entries y.point) q.topDir :=
  q.highAddress _ hy

abbrev lower_ready := q.lowerCache.ready
abbrev upper_ready := q.upperCache.ready

end Image


end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Wire
