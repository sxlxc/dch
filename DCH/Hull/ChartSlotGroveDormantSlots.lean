module

public import DCH.Hull.ChartSlotGroveIssued
public import DCH.Hull.ChartSlotGroveThread
import Mathlib.Tactic

/-! Each pending thread enumerates its own visible handles, in order, and is separate from the merger rows. -/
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


namespace Prepare
open JoinDelete.Physical.ForkPath (Packet)
open Merger.Physical (head Chain)
open JoinDelete.Physical.ForkPath.Borrowed.Compact.Zig.Trim (Receipt)

variable {v : Layer hs ranks d p H} {s t u : Store 16 9} {skipped : List Point} {loc : Point → ℕ}

theorem pointer_chain (chain : Merger.Physical.Chain L 1 X)
    (entry : ∀x∈X,Wire.word L x.addr 3=some (.ptr (loc x.point))) :
    Pointers L (head X) (X.map Merger.Physical.Cell.addr)
      ((X.map Merger.Physical.Cell.point).map loc) := by
  induction X with
  | nil => exact .nil
  | cons c cs ih =>
    obtain ⟨row,lk,_,next_,_,tail⟩ := chain
    exact .cons (entry c List.mem_cons_self) (by simp [FingerTree.Code.read,lk,next_])
      (ih tail (fun _ hx => entry _ (.tail _ hx)))

theorem lower_fields (pending : Dormant v L w) :
    ∀x∈v.pair.fork.lower,Wire.word L x.addr 3=some (.ptr (locate v.pair.fork.lowerCache.entries x.point)) :=
  fun _ hx => (pending.records _ (v.pair.lower (List.mem_map_of_mem hx)) 3 (.inl (by decide))).trans
    (v.pair.location_low hx).handleAt

theorem upper_fields (pending : Dormant v L w) :
    ∀x∈v.pair.fork.upper,Wire.word L x.addr 3=some (.ptr (locate v.pair.fork.upperCache.entries x.point)) :=
  fun _ hx => (pending.records _ (v.pair.upper (List.mem_map_of_mem hx)) 3 (.inl (by decide))).trans
    (v.pair.location_high hx).handleAt

theorem low_names (pending : Dormant v L w) (arg : s.reg 2=head v.pair.fork.lower) :
    let ids := v.pair.fork.lower.map Merger.Physical.Cell.addr
    let pub := v.before.visible.map (locate v.pair.fork.lowerCache.entries)
    Pointers L (s.reg 2) ids pub ∧ ids.Disjoint pub := by
  have ns := pointer_chain pending.lowerLevel.level.cells (lower_fields pending)
  have order : v.pair.fork.lower.map Merger.Physical.Cell.point=v.before.visible := by
    rw [Layer.before,JoinDelete.inputsAt_visible,v.pair.fork.lowerHull.points]
  rw [order,←arg] at ns
  refine ⟨ns,?_⟩
  intro i in_ act
  exact v.pair.fork.cacheApart (List.mem_append_left _ (private_addr pending.lower_ready act))
    (by rw [List.map_append];exact List.mem_append_left _ in_)

theorem high_names (pending : Dormant v L w) (arg : s.reg 2=head v.pair.fork.upper) :
    let ids := v.pair.fork.upper.map Merger.Physical.Cell.addr
    let pub := (JoinDelete.inputsAt false v.lines ∅).visible.map (locate v.pair.fork.upperCache.entries)
    Pointers L (s.reg 2) ids pub ∧ ids.Disjoint pub := by
  have ns := pointer_chain pending.parent.level.cells (upper_fields pending)
  rw [v.pair.fork.upperHull.points,←arg] at ns
  refine ⟨?_,?_⟩
  · rw [JoinDelete.inputsAt_visible,Finset.union_empty];exact ns
  intro i in_ act
  exact v.pair.fork.cacheApart (List.mem_append_right _ (private_addr pending.upper_ready act))
    (by rw [List.map_append];exact List.mem_append_right _ in_)

end Prepare

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Grove
