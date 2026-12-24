module

public import DCH.Hull.ChartSlotGroveIndexBind
import Mathlib.Tactic

/-! All public and private source tables survive installation of hidden downward links in private shell field seven. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Grove.Prepare.Operand.Index
open PointerMachine HeapFrame Kinetic JoinDelete.Physical
open Merger.Physical (Extends head)
open Merger.Physical.SourceSplice (Thread setField set_keys set_read Links nextAt build_chain)
open Merger.Physical.BridgeCode (Script Atom ops assign)
open Merger.Physical.SharedHandle (base_copy)
open Merger.Physical.SharedHandle.Retained (read_live)
open Wire (pair Vertex)
open scoped Classical

variable {H J K : Rows 9} {i j k node child leaf root : ℕ}
  {d : JoinDelete.Physical.Directory} {A B X Y : List Vertex} {S T : Finset Point}
  {x y : Vertex} {lo hi : Word} {s t : Store 16 9} {p : Point}

open Write (Changes)
variable {dir : ℕ} {I : Merger.Inputs}

theorem updates_thread (edit : Changes H K X) (old : Thread H node A) :
    Thread K node A :=
  ⟨old.forward.copy (fun i _ => edit.field _ _ (by decide)),
    old.backward.copy (fun i _ => edit.field _ _ (by decide)),old.unique,edit.chain old.cells⟩

def newCache (edit : Changes H K X) (old : Wire.SourcesAt H I dir) : Wire.SourcesAt K I dir :=
  ⟨old.regs,old.l,old.r,old.a,old.b,old.entries,
    Wire.ready_read old.ready (fun _ _ _ _ _ ne => edit.field _ _ ne)
      (fun _ _ _ f => edit.field _ _ (by omega)),
    fun q hq hx => (edit.field _ _ (by decide)).trans (old.hidden q hq hx)⟩

theorem scalar_off (cache : Wire.SourcesAt H I dir) {n : ℝ}
    (count : Wire.word H i 2=some (.scalar n)) :
    i∉(cache.a++cache.b).map Merger.Physical.Cell.addr := by
  intro hit
  obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hit
  obtain ⟨d,mem⟩ : ∃d : Bool,z∈if d then cache.b else cache.a :=
    (List.mem_append.mp hz).elim (fun h => ⟨false,h⟩) (fun h => ⟨true,h⟩)
  obtain ⟨e,he,oc,_⟩ := cache.ready.members mem
  cases Option.some.inj (count.symm.trans ((cache.ready.refs e he).2.1 d _ oc))

theorem updates_pub (edit : Changes H K X) (old : Wire.Published H p child i j dir) :
    Wire.Published K p child i j dir := by
  obtain ⟨slot,root_,parent,mark_,n,loc,xx,yy⟩ := old
  exact ⟨(edit.field _ _ (by decide)).trans slot,(edit.field _ _ (by decide)).trans root_,
    (edit.field _ _ (by decide)).trans parent,(edit.field _ _ (by decide)).trans mark_,n,
    (edit.field _ _ (by decide)).trans loc,(edit.field _ _ (by decide)).trans xx,
    (edit.field _ _ (by decide)).trans yy⟩

theorem updates_match {src : Wire.Sources} (edit : Changes H K X)
    (old : Wire.Matched H src y ∧ Wire.word H y.addr 2=some (.ptr node)) :
    Wire.Matched K src y ∧ Wire.word K y.addr 2=some (.ptr node) := by
  obtain ⟨⟨e,⟨a,t,ref,slot,test⟩,z,hz,pt,link⟩,owner⟩ := old
  exact ⟨⟨e,⟨a,t,(edit.field _ _ (by decide)).trans ref,
    (edit.field _ _ (by decide)).trans slot,test⟩,
    z,hz,pt,(edit.field _ _ (by decide)).trans link⟩,(edit.field _ _ (by decide)).trans owner⟩

variable (image : Wire.Image J H d S T A B i j child leaf root)
  (edit : Changes H K (image.lowerCache.a++image.lowerCache.b))

def newImage : Wire.Image J K d S T A B i j child leaf root where
  childDir := image.childDir
  topDir := image.topDir
  lower := image.lower
  upper := image.upper
  lowerLevel :=
    let off := scalar_off image.lowerCache (i:=child) (n:=(image.lower.length : ℝ))
      (Option.map_eq_some_iff.mpr ⟨_,image.lowerLevel.data,rfl⟩)
    ⟨(edit.other _ off).trans image.lowerLevel.data,updates_thread edit image.lowerLevel.level⟩
  parent :=
    let off := scalar_off image.lowerCache (i:=root) (n:=(image.upper.length : ℝ))
      (Option.map_eq_some_iff.mpr ⟨_,image.parent.data,rfl⟩)
    ⟨(edit.other _ off).trans image.parent.data,updates_thread edit image.parent.level⟩
  extractor :=
    ⟨(edit.other _ (scalar_off image.lowerCache image.extractor.count)).trans image.extractor.header⟩
  lowerHull := ⟨edit.chain image.lowerHull.chain,image.lowerHull.points,image.lowerHull.handles⟩
  upperHull := ⟨edit.chain image.upperHull.chain,image.upperHull.points,image.upperHull.handles⟩
  lowerCache := newCache edit image.lowerCache
  upperCache := newCache edit image.upperCache
  ownsNodes := image.ownsNodes
  disjointLevels := image.disjointLevels
  headerApart := image.headerApart
  cacheApart := image.cacheApart
  cacheSeparate := image.cacheSeparate
  lowerCopy := image.lowerCopy
  upperCopy := image.upperCopy
  low := fun _ h => updates_match edit (image.low _ h)
  high := fun _ h => updates_match edit (image.high _ h)
  lowAddress := fun _ h => updates_pub edit (image.lowAddress _ h)
  highAddress := fun _ h => updates_pub edit (image.highAddress _ h)

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Grove.Prepare.Operand.Index
