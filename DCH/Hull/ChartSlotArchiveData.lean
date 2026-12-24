module

public import DCH.Hull.ChartSlotArchiveValues
import Mathlib.Tactic

/-! Exact live payload and historical weight at the slot selected by the actual carry. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Grove
open Lift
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


namespace Historical
variable {past : Archived rep j} {v : Tagged hs hp j} {p : Point}

variable {s : Blocks.Work} {r : Route (epochHeight j)}

def advance (v : Tagged hs hp j) (past : Archived rep j) (p : Point) (r : Route (epochHeight j)) :=
  Function.update past r (promoted v past p)

theorem chosen (state : Blocks.State v db ids s m) (p : Point) (big room fresh_)
    (pick : retired v++v.data.frame.epoch.head.free=r::(v.add p big room fresh_).ret.data.frame.epoch.head.free) :
    let b := (v.add p big room fresh_).ret
    (∀q,q∈(original b r).lines ↔ q=p ∨ ∃i∈retired v,q∈(original v i).lines) ∧
      (original b r).weight=1+((retired v).map fun i => (original v i).weight).sum := by
  let f := v.data.frame.epoch.head
  let step := v.data.frame.add p big room fresh_
  let dest := (v.add p big room fresh_).ret.data.frame.epoch.head
  obtain ⟨a,choice,raw,ranks,_⟩ := Slot.tagged_choice v p big room fresh_
  have same := (List.cons.inj (pick.symm.trans raw)).1
  subst a
  obtain ⟨stage,_⟩ := tagged_stages v p big room fresh_ state
  obtain ⟨_,head,_⟩ := add_origin hs v.data.frame.store (degree j) (rankBudget j)
    p step.data step.returned
  have eq : step.data.primary.head=dest := head.trans (congrArg Catalog.Store.head step.updated)
  have output := choice.payload
  change step.data.primary.head.blocks.get r=_ at output
  rw [eq] at output
  obtain ⟨line,weight⟩ := values stage
  change (∀q,q∈(dest.blocks.get r).lines ↔ _) ∧ (dest.blocks.get r).weight=_
  rw [output]
  refine ⟨?_,weight.trans (congrArg (· + _) ((BlockState.primary hs).leaf_weight p))⟩
  intro q
  rw [line,show ((BlockState.primary hs).singleton p).ret.lines={p} from (BlockState.primary hs).leaf_set p,
    Finset.mem_singleton]
  rfl

theorem outside_retired {b : Tagged hs hp j}
    (finish : b.data.frame.epoch.head.ranks=(plan (degree j) v.data.frame.epoch.head.ranks).finish r)
    {i : Route (epochHeight j)} (hi : i∈b.data.frame.epoch.head.ranks.flatten)
    (diff : i≠r) : i∉retired v := by
  rw [finish,flatten_finish] at hi
  have rest := (List.mem_cons.mp hi).resolve_left diff
  have unique : v.data.frame.epoch.head.ranks.flatten.Nodup :=
    (List.nodup_append.mp v.data.frame.epoch.valid.1.distinct).1
  rw [plan_partition (degree j),List.append_assoc] at unique
  exact fun h => (List.nodup_append.mp unique).2.2 _ h _ rest rfl

theorem live_at (state : Blocks.State v db ids s m) (ok : Postponed v past) (new_ : Fresh v past p)
    (big room fresh_)
    (pick : retired v++v.data.frame.epoch.head.free=r::(v.add p big room fresh_).ret.data.frame.epoch.head.free) :
    let b := (v.add p big room fresh_).ret
    (original b r).lines=(promoted v past p).lines ∩ b.data.live ∧
      (original b r).weight=(promoted v past p).weight := by
  obtain ⟨lines,weight⟩ := chosen state p big room fresh_ pick
  obtain ⟨all_,mass⟩ := promoted_data state big ok new_
  have eq : (v.add p big room fresh_).ret.data.live=Insert.insert p v.data.live :=
    (v.data.frame.add p big room fresh_).geometry
  dsimp only
  constructor
  · ext q
    rw [lines,Finset.mem_inter,all_,eq,Finset.mem_insert]
    have curr (i) (hi : i∈retired v) : q∈(original v i).lines ↔ q∈(past i).lines ∧ q∈v.data.live := by
      rw [original,ok.live _ (retired_active hi),Finset.mem_inter]
    by_cases hit : q=p
    · simp [hit]
    simp only [hit,false_or]
    constructor
    · rintro ⟨i,hi,h⟩
      exact ⟨⟨i,hi,((curr i hi).mp h).1⟩,((curr i hi).mp h).2⟩
    rintro ⟨⟨i,hi,h⟩,mem⟩
    exact ⟨i,hi,(curr i hi).mpr ⟨h,mem⟩⟩
  · rw [weight,mass]
    exact congrArg (fun xs : List ℕ => 1+xs.sum) (List.map_congr_left fun i hi => ok.mass i (retired_active hi))

end Historical
end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Grove
