module

public import DCH.Hull.ChartSlotOwnerPosition
import Mathlib.Tactic

/-! Charge the single ownership walk to the final journal chain, including the no-carry case. -/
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

theorem final_size (st : Group.Stages hs m tab cache j ids seed events out js rs) :
    (UpperChain out.lines).length ≤
      (UpperChain seed.lines).length+((events.map Native.changeOf).map Writer.volume).sum := by
  induction st with
  | stop => simp
  | @more _ _ seed e _ _ _ _ _ first_ _ ih =>
    have same := first_.valid.2.2.2.1
    simp only [List.map_cons,List.sum_cons,Writer.volume,Native.changeOf,same]
    omega

theorem price (v : Tagged hs hp j) (p : Point) (big room fresh_)
    {s : Blocks.Work} (state : Blocks.State v db ids s m) {r : Route (epochHeight j)}
    (carried : (plan (degree j) v.data.frame.epoch.head.ranks).retired++
      v.data.frame.epoch.head.free=r::(v.add p big room fresh_).ret.data.frame.epoch.head.free) :
    let b := (v.add p big room fresh_).ret
    r∈b.data.frame.epoch.head.ranks.flatten ∧
      (chain b r).length≤(Journal.emitAdd v p big room fresh_).primary+2 := by
  let step := v.data.frame.add p big room fresh_
  let b := (v.add p big room fresh_).ret
  obtain ⟨stage,_⟩ := tagged_stages v p big room fresh_ state
  obtain ⟨a,choice,pick,ranks,_⟩ := Slot.tagged_choice v p big room fresh_
  have same := (List.cons.inj (carried.symm.trans pick)).1
  subst a
  obtain ⟨_,head,_⟩ := add_origin hs v.data.frame.store (degree j) (rankBudget j)
    p step.data step.returned
  have eq : step.data.primary.head=b.data.frame.epoch.head :=
    head.trans (congrArg Catalog.Store.head step.updated)
  have output := choice.payload
  change step.data.primary.head.blocks.get r=_ at output
  rw [eq] at output
  refine ⟨?_,?_⟩
  · rw [ranks,flatten_finish];exact List.mem_cons_self
  · have size := final_size stage
    rw [show ((BlockState.primary hs).singleton p).ret.lines={p} from
      (BlockState.primary hs).leaf_set p,BlockState.singleton_chain,List.length_singleton] at size
    have bill := Writer.queue_volume v p big room fresh_
    simp only [Native.added,List.map_cons,List.sum_cons] at bill
    change (UpperChain (b.data.frame.epoch.head.blocks.get r).lines).length≤_
    rw [output]
    exact size.trans ((Nat.add_le_add_right (show 1≤Writer.volume ([],[p]) from by
      simp [Writer.volume]) _).trans bill)

end Owner
end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Lift
