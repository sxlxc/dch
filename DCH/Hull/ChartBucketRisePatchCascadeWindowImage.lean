module

public import DCH.Hull.ChartBucketRisePatchCascadeWindowPacked
import Mathlib.Tactic

/-! Derive the full search representation from the root thread, current occurrence pins and live owners. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Lift.Owner
open PointerMachine HeapFrame Parametric Outer Catalog Kinetic Epoch.Group Group.Native IntervalTree
open Merger.Physical.BridgeCode (Script Atom ops assign)
open Buckets (Config)
open IntervalTree.BucketMemory.Native.Historical (Preserves)
open scoped Classical
namespace Marker
variable {g : Point → ℕ} {ps xs ys : List Point} {p q : Point} {c : Config}
  {w frame book next after : Rows 6} {s t : Desk} {piece : Piece} {pieces_ : List Piece}
  {head_ tag : Word} {fb : Fallback} {x : Fin 6 → Word}

open Merger.Physical.SourceSplice (nextAt Links)
variable {m : Rows 6} {loc : Point → ℕ} {H : Rows 9} {mate : ℕ → ℕ}
  {d : JoinDelete.Physical.Directory} {S : Finset Point} {root : Word}
  {cell : Merger.Physical.Cell} {cs : List Merger.Physical.Cell} {is : List ℕ}

def PinnedAt (g : Point → ℕ) (book : Rows 6) (v : Primary.Root d H S root) :=
  ∀cell∈v.cells,∃row,book.lookup (g cell.point)=some row ∧ row 1=.ptr cell.addr

theorem addresses (v : Primary.Root d H S root) (pins : PinnedAt g book v) :
    cells (address g book) (UpperChain S)=v.cells.map Merger.Physical.Cell.addr := by
  rw [cells,←v.hull.points,List.map_map]
  exact List.map_congr_left (fun cell hit => location (pins cell hit))

theorem tagged_tape {live : Finset Point}
    (ok : Layout book w frame s) (packed_ : Packed H w mate)
    (v : Primary.Root d H S root) (pins : PinnedAt g book v)
    (dir : Directory c g book frame live)
    (member : ∀p∈UpperChain S,p∈live)
    (cards : ∀p∈live,Paired c H w mate d p)
    (flat : pieces_.flatMap Piece.points=UpperChain S)
    (marks : ∀b∈pieces_,Labelled g book b) :
    Tape s.heap (address g book) g pieces_ := by
  have here (b) (hb : b∈pieces_) (q) (hq : q∈b.points) : q∈UpperChain S := by
    rw [←flat];exact List.mem_flatMap.mpr ⟨b,hb,hq⟩
  constructor
  · rw [flat,addresses v pins]
    exact lift_backward ok packed_ v.thread.backward.2
  · rw [flat,addresses v pins]
    exact lift_forward ok packed_ v.thread.forward.2
  · have sorted := ends_order (show (pieces_.flatMap Piece.points).Pairwise
        (fun a b => a.1<b.1) by rw [flat];exact upperChain_increasing S)
    rw [List.Nodup,List.pairwise_map]
    unfold ordered at sorted
    exact sorted.imp_of_mem fun {b a} hb ha lt e =>
      lt.ne (congrArg Prod.fst (dir.distinct (member _ (here b hb _ b.last_mem))
        (member _ (here a ha _ a.last_mem)) e))
  · intro b hb
    have last := here b hb _ b.last_mem
    rw [←v.hull.points] at last
    obtain ⟨cell,hx,eq⟩ := List.mem_map.mp last
    rw [←eq,location (pins _ hx)]
    obtain ⟨row,rd,ptr⟩ := pins cell hx
    exact ⟨_,_,rfl,ok.lookup rd,ptr⟩
  · intro b hb q hq
    have live_ := member q (here b hb q hq)
    have point := here b hb q hq
    rw [←v.hull.points] at point
    obtain ⟨cell,hx,rfl⟩ := List.mem_map.mp point
    rw [location (pins _ hx)]
    exact tag_at ok packed_ v hx (cards _ live_) (dir.origins _ live_) ((marks b hb).label _ hq)
  intro b hb q hq
  obtain ⟨row,rd,ptr⟩ := (marks b hb).label q hq
  exact ⟨_,_,rfl,ok.lookup rd,ptr⟩

end Marker
end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Lift.Owner
