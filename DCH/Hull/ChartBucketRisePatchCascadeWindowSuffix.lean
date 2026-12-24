module

public import DCH.Hull.ChartBucketRisePatchCascadeWindowFind
public import DCH.Hull.ChartSlotGroveEnqueue
import Mathlib.Tactic

/-! Read the tagged source from any suffix of a pinned root thread. -/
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

open Writer.Window (PatchAt CursorAt)
open Buckets.PairPage (mask)
open JoinDelete (newlyVisible)
open Buckets.Packet (LineStack)
open Kinetic.Tournament
variable {σ : Type} {op : Merger.Operations σ}
  {rep : σ → Merger.Inputs → Merger.LocatorTable → Prop} {φ : σ → ℕ} {C : ℕ}
  {hs : Merger.Spec op rep φ C} {D : ℕ → ℕ} {V : Type} {hp : VerticalHeap V D} {j : ℕ}
  {v : Tagged hs hp j} {live : p∈v.data.live} {big : 256≤j}
  {before after_ : List Point} {A : Finset ℕ} {origin : Desk}

open Merger.Physical.SourceSplice (nextAt Links)
variable {m : Rows 6} {loc : Point → ℕ} {H : Rows 9} {mate : ℕ → ℕ}
  {d : JoinDelete.Physical.Directory} {S : Finset Point} {root : Word}
  {cell : Merger.Physical.Cell} {cs : List Merger.Physical.Cell} {is : List ℕ}

variable {db : Slot.Table (epochHeight j)} {ids : List ℕ}
  {z k : Rows 6} {u : Desk}

theorem stream_suffix (r : Primary.Root d H S root)
    (pins : PinnedAt g book r)
    (eq : UpperChain S=before++ps) :
    Stream d H (startAt (address g book) ps) ps := by
  obtain ⟨left,right,eq_,_,tail⟩ := List.map_eq_append_iff.mp (r.hull.points.trans eq)
  have right_ (x) (hx : x∈right) : x∈r.cells := by rw [eq_];exact List.mem_append_right _ hx
  have begin_ : startAt (address g book) ps = Merger.Physical.head right := by
    rw [←tail, startAt, cells, List.map_map, List.map_congr_left
      (f:=address g book ∘ Merger.Physical.Cell.point) (g:=Merger.Physical.Cell.addr) (fun x hx => location (pins x (right_ x hx)))]
    cases right <;> rfl
  have chain := r.hull.chain
  rw [eq_] at chain
  rw [begin_,←tail]
  exact stream_of (Solo.drop_chain chain) (fun x hx => r.hull.handles x (right_ x hx))

theorem suffix (packed_ : Packed H w mate)
    (r : Primary.Root d H S root)
    (pins : PinnedAt g book r)
    (cards : ∀p∈UpperChain S,Paired c H w mate d p)
    (eq : UpperChain S=before++ps) :
    Writer.PointsOn (packedRows H mate) c w (startAt (address g book) ps) ps := by
  refine Writer.of_stream packed_ (stream_suffix r pins eq) ?_
  intro q hq
  exact (cards q (by rw [eq];exact List.mem_append_right _ hq)).tagged_fixed

end Marker
end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Lift.Owner
