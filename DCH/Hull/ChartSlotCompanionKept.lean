module

public import DCH.Hull.ChartSlotCompanionArmed
public import DCH.Hull.ChartSlotGroveSeparation
public import DCH.Hull.ChartSlotGroveFixed
import Mathlib.Tactic

/-! Identify the exact retained frame after reclaiming the upper private cache. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Wire.Mounted
open PointerMachine HeapFrame JoinDelete JoinDelete.Physical ExtractorGate
open Merger.Physical (Cell Extends)
open Merger.Physical.SourceSplice (setField set_read set_keys Thread)
open Merger.Physical.SharedHandle (Creation.Ready)
open Merger.Physical.SharedHandle.Alignment (Item locate addresses)
open scoped Classical

variable {H K J L : Rows 9} {A B : List Cell} {d : JoinDelete.Physical.Directory}
  {S T : Finset Point} {l r child leaf root : ℕ} {m : ExtractorMove.Mem}
variable (q : Mounted H K d S T A B l r child leaf root)

open Merger.Physical (head Chain)
open Merger.Physical.BridgeCode (Script Atom ops assign)
variable {X : List Cell} {s : ExtractorMove.Mem} {pivot : Cell}

open Grove.Prepare (PublicHeader)
variable {i : ℕ} {c : Cell}

def gone : List ℕ :=
  let x := q.fork.upperCache
  Reclaim.privateRows q.fork.topDir x.l x.r (locate x.entries) x.a x.b++addresses x.a x.b

def kept (m : ExtractorMove.Mem) := Reclaim.erased (q.armed_ m).heap q.gone

theorem gone_subset (hi : i∈q.gone) : i∈q.fork.upperCache.rows := by
  let x := q.fork.upperCache
  rcases List.mem_append.mp hi with first|last
  · rcases List.mem_append.mp first with ref|hdr
    · obtain ⟨v,hv,rfl⟩ := List.mem_map.mp ref
      have mem : v∈x.a++x.b := hv
      obtain ⟨d,mem'⟩ : ∃d : Bool,v∈if d then x.b else x.a :=
        (List.mem_append.mp mem).elim (fun h => ⟨false,h⟩) (fun h => ⟨true,h⟩)
      obtain ⟨e,he,_,_,name⟩ := q.upper_ready.members mem'
      exact List.mem_append_right _ (name ▸ List.mem_map_of_mem (f:=Item.addr) he)
    apply List.mem_append_left;apply List.mem_append_left
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hdr ⊢
    tauto
  exact List.mem_append_left _ (List.mem_append_right _ last)

theorem old_off (hi : i∈H.keys) : i∉q.gone :=
  fun inside => q.fresh_ _ (q.private_ (List.mem_append_right _ (q.gone_subset inside))) hi

theorem parent_off : root∉q.gone := by
  have header : PublicHeader K root := by
    refine ⟨⟨(q.fork.upper.length : ℝ),Option.map_eq_some_iff.mpr ⟨_,q.parent.data,rfl⟩⟩,
      .inr ⟨child,(q.fork.lower.length : ℝ),Option.map_eq_some_iff.mpr ⟨_,q.parent.data,rfl⟩,
      Option.map_eq_some_iff.mpr ⟨_,q.lowerLevel.data,rfl⟩⟩⟩
  exact fun inside => header.disjoint q.currentImage.upperCache (q.gone_subset inside)

theorem leaf_off : leaf∉q.gone := by
  have header : PublicHeader K leaf :=
    ⟨⟨0,q.extractor.count⟩,.inl (Option.map_eq_some_iff.mpr ⟨_,q.extractor.header,rfl⟩)⟩
  exact fun inside => header.disjoint q.currentImage.upperCache (q.gone_subset inside)

theorem upper_off (mem : c∈q.fork.upper) : c.addr∉q.gone := by
  intro inside
  exact q.fork.cacheApart (List.mem_append_right _ (q.gone_subset inside))
    (List.mem_map_of_mem (List.mem_append_right _ mem))

theorem kept_lookup (m : ExtractorMove.Mem) (off : i∉q.gone) :
    (q.kept m).lookup i=(q.armed_ m).heap.lookup i := by
  simp [kept,Reclaim.erased,MergerOutput.erased_lookup,off]

theorem kept_read (ext : Extends K m.heap) (off : i∉q.gone) (f) :
    FingerTree.Code.read (q.kept m) i f=
      if i=root ∧ f=6 then some (m.reg 0)
      else if i∈q.fork.upper.map Cell.addr ∧ f=5 then some .nil
      else if i=root ∧ f=7 then some (m.reg 2) else FingerTree.Code.read m.heap i f := by
  rw [←q.armed_read ext,FingerTree.Code.read,q.kept_lookup _ off]
  rfl

theorem kept_old (ext : Extends K m.heap) : Extends H (q.kept m) := by
  intro i r rd
  have hi : i∈H.keys := Finmap.mem_of_lookup_eq_some rd
  have ne : i≠root :=
    fun e => q.fresh_ _ (q.header List.mem_cons_self) (e ▸ hi)
  have skip : i∉q.fork.upper.map Cell.addr := fun inside => q.fresh_ _ (q.upper inside) hi
  have eq (f) : FingerTree.Code.read (q.kept m) i f=some (r f) := by
    rw [q.kept_read ext (q.old_off hi)]
    simp [ne,skip,FingerTree.Code.read,ext _ _ (q.extends_ _ _ rd)]
  obtain ⟨a,ra,_⟩ := Option.map_eq_some_iff.mp (eq 0)
  have same : a=r := by
    funext f
    simpa [FingerTree.Code.read,ra] using eq f
  rw [ra,same]

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Wire.Mounted
