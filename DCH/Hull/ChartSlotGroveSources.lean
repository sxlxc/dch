module

public import DCH.Hull.ChartSlotGroveTables
public import DCH.Hull.ChartSlotGrovePacket
import Mathlib.Tactic

/-! The exact private source spines name the caller bases of both child hulls, and every new report base is distinct from the private headers. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Grove
open PointerMachine HeapFrame Parametric Kinetic Epoch.Group Group.Native
open Merger.Physical (Extends)
open Merger.Physical.SourceSplice (Thread)
open Outer (Block)
open scoped Classical
variable {σ : Type} {op : Merger.Operations σ}
  {rep : σ → Merger.Inputs → Merger.LocatorTable → Prop} {φ : σ → ℕ} {C : ℕ}
  {hs : Merger.Spec op rep φ C} {H J K L D : Rows 9} {i j k node child leaf root : ℕ}
  {d : JoinDelete.Physical.Directory} {v : Fin 9 → Word} {w : Word}
  {l r out : Block rep} {bs : List (Block rep)} {ranks pool : Finset ℕ}
  {A B X : List Merger.Physical.Cell} {S T : Finset Point}
  {q : Wire.Mounted H J d S T A B i j child leaf root}


open Wire (pair Mounted)
open Merger.Physical.SharedHandle.Alignment (locate)
open Merger.Physical (Cell)
variable {p : Point} {x y z : Merger.Physical.Cell} {n a : ℕ} {side : Bool}


open Merger.Physical.SourceSplice (setField set_keys set_read)
open Merger.Physical.BridgeCode (Script Atom ops assign)
open Descent (Machine Untouched marker Search)
open Lift (Kept)
variable {s t u : Machine} {m k frame : Rows 6} {mate : ℕ → ℕ}
  {base : ℕ}

open JoinDelete (inputsAt)
variable {e : Destination hs ranks d p K} {next : ℕ → ℕ}

theorem same_bases {Y : List Merger.Physical.Cell} (bases : X.map Cell.base=Y.map Cell.base)
    (points : X.map Cell.point=Y.map Cell.point) (old : ∀x∈Y,x.base=d.base x.point) :
    ∀x∈X,x.base=d.base x.point := by
  have copied : X.map Cell.base=(X.map Cell.point).map d.base := by
    rw [bases,points,List.map_map]
    exact List.map_congr_left old
  rw [List.map_map] at copied
  exact List.map_inj_left.mp copied

namespace Layer
variable (v : Layer hs ranks d p H)

theorem lower_bases :
    let c := v.pair.fork.lowerCache
    ∀x∈c.a++c.b,x.base=d.base x.point := by
  apply same_bases v.pair.fork.lowerCopy
  · rw [List.map_append,List.map_append,v.pair.lower_ready.left,v.pair.lower_ready.right,
      v.children.left.points,v.children.right.points];rfl
  · intro x hx
    exact (List.mem_append.mp hx).elim (v.children.left.handles x) (v.children.right.handles x)

theorem upper_bases :
    let c := v.pair.fork.upperCache
    ∀x∈c.a++c.b,x.base=d.base x.point := by
  refine same_bases v.pair.fork.upperCopy ?_ v.pair.fork.lowerHull.handles
  rw [List.map_append,v.pair.upper_ready.left,v.pair.upper_ready.right,v.pair.fork.lowerHull.points]
  change UpperChain v.lines++UpperChain ∅=UpperChain v.lines
  rw [SingletonEdit.Upper.empty,List.append_nil]

theorem lower_private :
    let c := v.pair.fork.lowerCache
    ∀q∈packet v.chosen.lines p,d.base q∉[v.pair.fork.childDir,c.l,c.r] := by
  intro c q hq inside
  have old := v.selected_tree.base (v.fresh hq).1
  exact v.pair.fresh_ _ (v.pair.private_ (List.mem_append_left _
    (List.mem_append_left _ (List.mem_append_left _ inside)))) old

theorem upper_private :
    let c := v.pair.fork.upperCache
    ∀q∈packet v.lines p,d.base q∉[v.pair.fork.topDir,c.l,c.r] := by
  intro c q hq inside
  have old : d.base q∈v.prior.keys :=
    (Finset.mem_union.mp (packet_source hq).1).elim v.lhs.base v.rhs.base
  exact v.pair.fresh_ _ (v.pair.private_ (List.mem_append_right _
    (List.mem_append_left _ (List.mem_append_left _ inside)))) old

end Layer

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Grove
