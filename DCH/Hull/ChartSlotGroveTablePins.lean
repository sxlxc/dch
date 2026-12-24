module

public import DCH.Hull.ChartSlotGroveTableSurvivors
public import DCH.Hull.ChartSlotGroveEnqueue
import Mathlib.Tactic

/-! The owner directory covers the entire returned chain. New appearances use the repointed slots. Every other occurrence is retained in place. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Lift
open PointerMachine HeapFrame Parametric Kinetic Epoch.Group Group.Native
open Merger.Physical (Extends)
open Outer (Block)
open Kinetic.Tournament
open Arena (front)
open scoped Classical

variable {σ : Type} {op : Merger.Operations σ}
  {rep : σ → Merger.Inputs → Merger.LocatorTable → Prop} {φ : σ → ℕ} {C : ℕ}
  {hs : Merger.Spec op rep φ C} {d : JoinDelete.Physical.Directory}
  {m w frame : Rows 6} {h j a : ℕ} {tab : Slot.Table h} {ids : List ℕ} {rs : List (Route h)}
  {cache : Cache (Block rep) h} {seed : Block rep} {event : Outer.Birth rep}
  {H : Rows 9} {mate : ℕ → ℕ} {events : List (Outer.Birth rep)} {js : List ℕ}
  {out : Block rep}


open Outer Catalog
variable {V : Type} {D : ℕ → ℕ} {hp : VerticalHeap V D} {db : Slot.Table (epochHeight j)}

namespace Owner
open IntervalTree
open Merger.Physical.BridgeCode (Script Atom ops assign)
open Buckets (Config)
variable {c : Config} {p : Point} {v : Tagged hs hp j} {s : Desk}
  {g : Point → ℕ} {book next after : Rows 6} {slot : Word} {ps : List Point}

open IntervalTree.BucketMemory.Native.Historical (Preserves)
open JoinDelete (inputsAt)
open SingletonEdit

namespace Solo

variable {fb : Fallback} {archive : Rows 6} {t : Desk} {big : 256≤j} {live : p∈v.data.live}
  {J K : Rows 9} {l r child leaf_ root : ℕ} {side : Bool}
  {S T : Finset Point} {A B : List Merger.Physical.Cell} {fork : Wire.Mounted J H d S T A B l r child leaf_ root}

variable {T₀ : Rows 9} {at_ : At v p live db m fork side}
  {z : Rows 6} {nextMate : ℕ → ℕ}
open Buckets.Packet (LineStack)


open Grove Upward
variable {node n work : ℕ} {x : Merger.Physical.Cell} {trees : List (Finset Point)}
  {u : Desk} {k b : Rows 6} {afterMate : ℕ → ℕ}

open Merger.Physical.SourceSplice (Thread)
open JoinDelete.Physical (JoinVisibility.HullList)
variable {X : List Merger.Physical.Cell}

theorem original_node (entered : Entered v p live db m H d s) (ptr : s.reg 1=.ptr node) :
    ∃q : Root d H (removedLines v p live) (content m db (Slot.target v p live)).block,
      q.node=node := by
  obtain ⟨q,_,_,_,_,_,_,root,_⟩ := entered.cell
  exact ⟨q,Word.ptr.inj (root.symm.trans ptr)⟩

theorem placed_positions {evidence : Prop}
    (route : RoutedTree v p big live c d db ids m b w H mate fb g book frame s evidence)
    (ptr : s.reg 1=.ptr node)
    (receipt : Cleanup.Arrival m d p H node (removedLines v p live) s t K)
    (dir : Directory c g book frame (v.erase p big live).ret.data.live)
    (written : PlacedReport d K node (removedLines v p live) p g
      (.ptr (db.addr (Slot.target v p live))) book next)
    (chain : Thread K node X) :
    ∀y∈X,∃row,next.lookup (g y.point)=some row ∧
      row 0=.ptr (db.addr (Slot.target v p live)) ∧ row 1=.ptr y.addr := by
  obtain ⟨left,xs,right,ordered,hull,labels,set_⟩ := written
  obtain rfl := Prepare.Operand.Index.same_cells ordered chain
  have all := hull.points
  have distinct : ((left++xs++right).map Merger.Physical.Cell.point).Nodup := by
    rw [all]
    exact (upperChain_increasing _).imp (fun lt e => lt.ne (congrArg Prod.fst e))
  have inside {y} (mem : y∈left++xs++right) :
      y.point∈(v.erase p big live).ret.data.live := by
    apply member (r:=Slot.target v p live)
    change y.point∈changed v p big live
    rw [after_chain,←all]
    exact List.mem_map_of_mem mem
  intro y hy
  by_cases hit : g y.point∈(xs.map Merger.Physical.Cell.point).map g
  · obtain ⟨_,in_,addr⟩ := List.mem_map.mp hit
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp in_
    have here : z∈left++xs++right := List.mem_append_left _ (List.mem_append_right _ hz)
    have same := dir.distinct (inside here) (inside hy) addr
    obtain rfl := List.inj_on_of_nodup_map distinct here hy same
    obtain ⟨_,_,now⟩ := set_.set _ hz
    exact ⟨_,now,rfl,rfl⟩
  rw [set_.outside _ hit]
  have visible : y.point∈UpperChain ((removedLines v p live).erase p) := by
    rw [←all];exact List.mem_map_of_mem hy
  have prior : y.point∈UpperChain (removedLines v p live) := by
    by_contra no
    apply hit
    rw [labels]
    exact List.mem_map_of_mem (List.mem_filter.mpr ⟨visible,decide_eq_true no⟩)
  obtain ⟨root,head⟩ := original_node route.path.entered ptr
  rw [←root.hull.points] at prior
  obtain ⟨z,hz,pt⟩ := List.mem_map.mp prior
  have diff := (Finset.mem_erase.mp (upperVertices_subset _ (mem_upperChain.mp visible))).1
  have start : Thread H node root.cells := head ▸ root.thread
  have kept := receipt.retain _ start _ ordered _ hz (by rw [pt];exact diff)
  obtain rfl := List.inj_on_of_nodup_map distinct kept hy pt
  exact route.pins _ (Slot.target_active v p live) root _ hz

end Solo

end Owner
end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Lift
