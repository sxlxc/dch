module

public import DCH.Hull.ChartSlotWireMappedMounted
import Mathlib.Tactic

/-! Reconstruct the two ready caches on the current heap before transporting the entire recursive forest. -/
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
  {base node : ℕ} {rows : List ℕ}


open Lift (moved)
variable {U : Rows 9} {g : Names}

theorem Mounted.hidden (q : Mounted H K d S T A B l r child leaf root)
    {I dir} (c : SourcesAt q.after_ I dir) (sub : ∀i∈c.rows,i∈q.issued.ownedRows) :
    ∀p∈I.points,p∉I.visible → word K (Merger.Physical.SharedHandle.Alignment.locate c.entries p) 5=some .nil := by
  intro p hp off
  obtain ⟨e,he,_,addr⟩ := handle_mem c.ready hp
  exact (q.single _ (sub _ (List.mem_append_right _ (by rw [addr];exact List.mem_map_of_mem he))) 5).trans
    (c.hidden p hp off)

noncomputable def Mounted.currentImage (q : Mounted H K d S T A B l r child leaf root) :
    Image H K d S T A B l r child leaf root where
  childDir := q.fork.childDir
  topDir := q.fork.topDir
  lower := q.fork.lower
  upper := q.fork.upper
  lowerLevel := q.lowerLevel
  parent := q.parent
  extractor := q.extractor
  lowerHull := ⟨q.lowerLevel.level.cells,q.fork.lowerHull.points,q.fork.lowerHull.handles⟩
  upperHull := ⟨q.parent.level.cells,q.fork.upperHull.points,q.fork.upperHull.handles⟩
  lowerCache :=
    let c := q.fork.lowerCache
    ⟨c.retained.regs,c.l,c.r,c.a,c.b,c.entries,q.lower_ready,
      q.hidden c (fun _ h => q.private_ (List.mem_append_left _ h))⟩
  upperCache :=
    let c := q.fork.upperCache
    ⟨c.retained.regs,c.l,c.r,c.a,c.b,c.entries,q.upper_ready,
      q.hidden c (fun _ h => q.private_ (List.mem_append_right _ h))⟩
  ownsNodes := ⟨q.fork.ownsNodes.1,fun _ hi => q.fresh_ _ (q.header hi)⟩
  disjointLevels := q.fork.disjointLevels
  headerApart := q.fork.headerApart
  cacheApart := q.fork.cacheApart
  cacheSeparate := q.fork.cacheSeparate
  lowerCopy := q.fork.lowerCopy
  upperCopy := q.fork.upperCopy
  low := q.low
  high := q.high
  lowAddress := fun _ h => q.location_low h
  highAddress := fun _ h => q.location_high h


noncomputable def Mounted.rename (q : Mounted H J d S T A B l r child leaf root)
    (old : Embeds g ∅ H U) (emb : Embeds g ∅ J K) :
    Mounted U K (Lift.directory g d) S T (A.map (moved g)) (B.map (moved g))
      (g l) (g r) (g child) (g leaf) (g root) := by
  refine ⟨U,K,q.currentImage.rename old emb,renamed_extension old emb q.extends_,?_,
    fun _ _ => rfl,fun _ _ _ x y => ⟨x,y⟩⟩
  rw [Image.rename_rows]
  intro i hi
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hi
  exact names_fresh old (q.fresh_ _ hv)



end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Wire
