module

public import DCH.Hull.ChartSlotWireMappedLinks
import Mathlib.Tactic

/-! The two represented mergers commute with the address injection of the packing machine. -/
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


open Merger.Physical.SharedHandle
open Merger.Physical.SharedHandle.Alignment
open Merger.Physical.SharedHandle.Creation (headers markWord)
open Lift (moved renamed_read renamed_thread)
variable {g : Names} {es : List Item} {I : Merger.Inputs} {p : Point}
  {regs : FingerTree.Code.Registers}

variable {U : Rows 9}

noncomputable def SourcesAt.rename (c : SourcesAt H I dir) (emb : Embeds g ∅ H K) :
    SourcesAt K I (g dir) :=
  ⟨mappedRegs g c.regs,g c.l,g c.r,c.a.map (moved g),c.b.map (moved g),
    c.entries.map (mapped g),names_ready emb c.ready,by
      intro p hp off
      obtain ⟨e,he,pt,_⟩ := handle_mem c.ready hp
      have addr := mapped_mem g c.ready.points he
      rw [pt] at addr
      rw [addr]
      exact renamed_read emb (c.hidden p hp off)⟩

theorem SourcesAt.rename_rows (c : SourcesAt H I dir) (emb : Embeds g ∅ H K) :
    (c.rename emb).rows=c.rows.map g := by
  simp only [rows,rename,sourceAddrs,handleAddrs,List.map_append,List.map_cons,List.map_nil]

theorem names_fresh (emb : Embeds g ∅ H K) (away : i∉H.keys) : g i∉K.keys := by
  rw [emb.keys]
  intro hit
  rcases Finset.mem_union.mp hit with emp|mem
  · simp at emp
  obtain ⟨j,hj,eq⟩ := Finset.mem_image.mp mem
  exact away (g.injective eq ▸ hj)

namespace Image
variable (q : Image H J d S T A B l r child leaf root)

noncomputable def rename (old : Embeds g ∅ H U) (emb : Embeds g ∅ J K) :
    Image U K (Lift.directory g d) S T (A.map (moved g)) (B.map (moved g))
      (g l) (g r) (g child) (g leaf) (g root) where
  childDir := g q.childDir
  topDir := g q.topDir
  lower := q.lower.map (moved g)
  upper := q.upper.map (moved g)
  lowerLevel := rename_level emb q.lowerLevel
  parent := rename_level emb q.parent
  extractor := rename_extractor emb q.extractor
  lowerHull := rename_hull emb q.lowerHull
  upperHull := rename_hull emb q.upperHull
  lowerCache := q.lowerCache.rename emb
  upperCache := q.upperCache.rename emb
  ownsNodes := by
    refine ⟨q.ownsNodes.1.map g.injective,?_⟩
    intro i hi
    change i∈[root,child,leaf].map g at hi
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hi
    exact names_fresh old (q.ownsNodes.2 _ hv)
  disjointLevels := by
    rw [sourceAddrs,sourceAddrs];exact List.disjoint_map g.injective q.disjointLevels
  headerApart := by
    rw [←List.map_append,sourceAddrs];exact List.disjoint_map g.injective q.headerApart
  cacheApart := by
    rw [SourcesAt.rename_rows,SourcesAt.rename_rows,←List.map_append,←List.map_append,sourceAddrs]
    exact List.disjoint_map g.injective q.cacheApart
  cacheSeparate := by
    rw [SourcesAt.rename_rows,SourcesAt.rename_rows]
    exact List.disjoint_map g.injective q.cacheSeparate
  lowerCopy := by
    simp only [SourcesAt.rename,←List.map_append,baseAddrs,q.lowerCopy]
  upperCopy := by
    simp only [SourcesAt.rename,←List.map_append,baseAddrs,q.upperCopy]
  low := names_match emb q.low
  high := names_match emb q.high
  lowAddress := by
    intro z hz
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hz
    apply names_location emb q.lowerCache (q.location_low hv)
    rw [JoinDelete.inputsAt_visible,←q.lowerHull.points];exact List.mem_map_of_mem hv
  highAddress := by
    intro z hz
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hz
    apply names_location emb q.upperCache (q.location_high hv)
    rw [JoinDelete.inputsAt_visible,Finset.union_empty,←q.upperHull.points];exact List.mem_map_of_mem hv

theorem rename_rows (old : Embeds g ∅ H U) (emb : Embeds g ∅ J K) :
    (q.rename old emb).ownedRows=q.ownedRows.map g := by
  simp only [ownedRows,rename,SourcesAt.rename_rows,List.map_append,sourceAddrs,List.map_cons,List.map_nil]

end Image


end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Wire
