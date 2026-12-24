module

public import DCH.Hull.ChartBucketRisePatchCascadeWindowRepoint
import Mathlib.Tactic

/-! Recover the physical predecessor cursor after reporting and repinning newly visible points. -/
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

open SingletonEdit Grove Upward
open Merger.Physical.SourceSplice (Thread)
open Solo (PlacedReport original_node changed after_chain return_card LinkedRoot Unmoved)
variable {nextMate : ℕ → ℕ} {node : ℕ} {K : Rows 9} {b : Rows 6}
  {X : List Merger.Physical.Cell}

variable {evidence : Prop} {ρ : Word}

abbrev Written (v : Tagged hs hp j) (p : Point) (live : p∈v.data.live)
    (db : Slot.Table (epochHeight j)) (d : JoinDelete.Physical.Directory)
    (K : Rows 9) (node : ℕ) (g : Point → ℕ) (book next : Rows 6) :=
  PlacedReport d K node (removedLines v p live) p g
    (.ptr (db.addr (Slot.target v p live))) book next

theorem written_keys (written : Written v p live db d K node g book next) :
    next.keys=book.keys := by
  obtain ⟨_,_,_,_,_,_,done_⟩ := written
  exact done_.keys

theorem directory_keys {live_ : Finset Point} (dir : Directory c g book frame live_)
    (eq : next.keys=book.keys) : Directory c g next frame live_ := by
  refine ⟨dir.distinct,dir.origins,fun q hq => ?_⟩
  change g q∈next.keys
  rw [eq];exact dir.allocated _ hq

theorem in_target (big : 256≤j)
    (inside : q∈UpperChain ((removedLines v p live).erase p)) :
    q∈(v.erase p big live).ret.data.live := by
  rw [erased_live]
  obtain ⟨ne,mem⟩ := Finset.mem_erase.mp (upperVertices_subset _ (mem_upperChain.mp inside))
  exact Finset.mem_erase.mpr ⟨ne,Lifted.slot_subset v.data.frame _ mem⟩

theorem previous_address
    (written : Written v p live db d K node g book next)
    (dir : Directory c g book frame (v.erase p big live).ret.data.live)
    (prior : q∈UpperChain (removedLines v p live))
    (now : q∈UpperChain ((removedLines v p live).erase p)) :
    address g book q=address g next q := by
  obtain ⟨left,xs,right,_,hull,ys,set_⟩ := written
  have out : g q∉(xs.map Merger.Physical.Cell.point).map g := by
    rw [ys]
    intro hit
    obtain ⟨z,hz,same⟩ := List.mem_map.mp hit
    obtain ⟨inside,fresh⟩ := List.mem_filter.mp hz
    obtain rfl := dir.distinct (in_target big inside) (in_target big now) same
    exact (of_decide_eq_true fresh) prior
  unfold address
  rw [set_.outside _ out]

end Marker
end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Lift.Owner
