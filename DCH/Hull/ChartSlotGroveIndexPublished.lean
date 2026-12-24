module

public import DCH.Hull.ChartSlotGroveIndexView
import Mathlib.Tactic

/-! Retained public handles identify the canonical owner and its slot in either input. -/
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

open Merger.Physical (Base)
open JoinDelete.Physical.ForkPath.Borrowed
open SingletonEdit.Upper (side)
open Wire (Scanned)

variable {σ : Type} {op : Merger.Operations σ}
  {rep : σ → Merger.Inputs → Merger.LocatorTable → Prop} {φ : σ → ℕ} {C : ℕ}
  {hs : Merger.Spec op rep φ C} {ranks : Finset ℕ} {v : Layer hs ranks d p H}
  {I : Merger.Inputs} {loc name : Point → ℕ} {dir ll rr : ℕ}
  {P Q U V E F Z W : List Vertex} {skipped : List Point}
  {b a c u : Store 16 9} {w : Word}

local notation "report_" => (packet v.lines p)
local notation "lowerRows" => v.pair.fork.lowerCache
local notation "upperRows" => v.pair.fork.upperCache

open Merger.Physical.SharedHandle.Alignment (locate)
open JoinDelete (inputsAt)

theorem CacheView.published {cache : Wire.SourcesAt J I dir} {l r : ℕ}
    (view : CacheView cache ll rr P Q loc)
    (current : Compact.Stored d dir ll rr P Q I loc J)
    (root : JoinLevel.Root J node dir l r X) (hit : x.point∈I.visible)
    (field : Wire.word J x.addr 3=some (.ptr (loc x.point))) :
    Wire.Published J x.point node x.addr (locate cache.entries x.point) dir := by
  obtain ⟨_,idx⟩ := current.1.index
  have mem := upperVertices_subset _ (mem_upperChain.mp hit)
  obtain ⟨_,_,parent,mark⟩ := idx.refs _ ((map_points current).mpr mem)
  rw [ite_eq_left hit] at mark
  rw [view.2.2.2.2 _ mem]
  obtain ⟨id,row,rd,x,y⟩ := current.1.point hit
  exact ⟨field,Option.map_eq_some_iff.mpr ⟨_,root.data,rfl⟩,parent,mark,
    _,id,Option.map_eq_some_iff.mpr ⟨_,rd,x⟩,Option.map_eq_some_iff.mpr ⟨_,rd,y⟩⟩

theorem source_tag (cache : Wire.SourcesAt J (inputsAt false S T) dir)
    (apart : Disjoint S T) (slot : Wire.word J x.addr 3=some (.ptr (locate cache.entries x.point)))
    (e : Bool) (inside : x.point∈UpperChain (if e then T else S)) :
    Wire.sideTag J x e := by
  cases e
  · obtain ⟨tag,rd,eq⟩ := ForkPath.direction (side:=false) cache.ready apart inside
    exact ⟨_,tag,slot,rd,eq⟩
  · obtain ⟨tag,rd,eq⟩ := ForkPath.direction (side:=true) (S:=T) (T:=S) cache.ready apart.symm inside
    exact ⟨_,tag,slot,rd,eq⟩

theorem matched (cache : Wire.SourcesAt J (inputsAt false S T) dir)
    (apart : Disjoint S T) (slot : Wire.word J x.addr 3=some (.ptr (locate cache.entries x.point)))
    (left : A.map Merger.Physical.Cell.point=UpperChain S)
    (right : B.map Merger.Physical.Cell.point=UpperChain T)
    (down : ∃e,∃y∈pair A B e,y.point=x.point ∧ Wire.word J x.addr 5=some (.ptr y.addr)) :
    Wire.Matched J (pair A B) x := by
  obtain ⟨e,y,hy,pt,edge⟩ := down
  refine ⟨e,source_tag cache apart slot e ?_,y,hy,pt,edge⟩
  rw [←pt]
  cases e
  · change y.point∈UpperChain S
    rw [←left];exact List.mem_map_of_mem hy
  · change y.point∈UpperChain T
    rw [←right];exact List.mem_map_of_mem hy

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Grove.Prepare.Operand.Index
