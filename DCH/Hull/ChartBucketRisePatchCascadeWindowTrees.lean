module

public import DCH.Hull.ChartBucketRisePatchCascadeWindowQueue
import Mathlib.Tactic

/-! Read off the protected catalog for each rank of the erase result. -/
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

open ChainTree
variable {r : Route (epochHeight j)} {mid : Rows 6}

theorem at_target (v : Tagged hs hp j) (p : Point) (big live) :
    ((v.erase p big live).ret.data.frame.chunks.get (Slot.target v p live)) =
      if Visible v p live then (update v p live).tree else
        v.data.frame.chunks.get (Slot.target v p live) := by
  let k := checkedRun (v.data.hit p) (v.data.LiveHit p) (v.data.actual_hit p live)
  let f := v.data.frame
  let z := f.erase k.ret.1.1 k.ret.1.2 k.ret.2.1 k.ret.2.2.1 big Rebuild.logBudget_mono
  obtain ⟨_,_,pat,_⟩ := remove_origin hs f.store (rankBudget j) f.epoch.valid.2.2
    k.ret.1.1 z.data z.returned
  have result := erase_layout hs f.store (rankBudget j) f.epoch.valid.2.2
    k.ret.1.1 z.data z.returned k.ret.1.2.slot
  rw [z.updated,z.slot,ite_eq_left rfl,pat] at result
  split
  · rename_i seen
    have hit : z.data.primary.hit=true := by rw [z.hit,k.ret.2.2.2];exact seen
    rw [ite_eq_left hit,z.exposed,z.slot,z.line,k.ret.2.2.2] at result
    exact result
  · rename_i miss
    have off : ¬z.data.primary.hit=true := by rw [z.hit,k.ret.2.2.2];exact miss
    rw [ite_eq_right off] at result
    exact result

theorem Marked.hidden (marks : Marked v g book) (big : 256≤j) (miss : ¬Visible v p live) :
    Marked (v.erase p big live).ret g book := by
  intro i hi
  rw [(erase_order v p big live).1] at hi
  by_cases same : i = Slot.target v p live
  · subst i
    rw [at_target,ite_eq_right miss];exact marks _ hi
  rw [((Slot.erase_held v p big live).2 _ same).2];exact marks _ hi

theorem Marked.bottom (marks : Marked v g book) (big : 256≤j) (small : rankZero v p live) :
    Marked (v.erase p big live).ret g book := by
  intro i hi b hb
  by_cases same : i = Slot.target v p live
  · subst i
    have in_ : b.last∈UpperChain ((removedLines v p live).erase p) := by
      rw [←after_chain v p big live]
      unfold Solo.changed chain
      rw [←((v.erase p big live).ret.data.frame.valid _).1]
      exact List.mem_flatMap.mpr ⟨_,hb,b.last_mem⟩
    rw [removedLines,leaf_lines v p live small,Finset.erase_singleton,
      show UpperChain ∅=[] from (empty_rep 1).1.symm] at in_
    cases in_
  rw [(erase_order v p big live).1] at hi
  rw [((Slot.erase_held v p big live).2 _ same).2] at hb
  exact marks _ hi _ hb

end Marker
end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Lift.Owner
