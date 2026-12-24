module

public import DCH.Hull.ChartSlotArchiveSchedule
import Mathlib.Tactic

/-! A promoted block keeps exactly its historical inputs and its weight counts each input once. -/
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

theorem values (ok : Group.Stages hs m tab cache j ids seed events out js rs) :
    (∀p,p∈out.lines ↔ p∈seed.lines ∨ ∃i∈rs,p∈(cache.get i).lines) ∧
    out.weight=seed.weight+(rs.map (fun i => (cache.get i).weight)).sum := by
  induction ok with
  | stop => simp
  | @more _ _ x e xs es b _ ys step tail ih =>
    let P := BlockState.primary hs
    have keys : e.output.lines=blockUnion P e.inputs :=
      (congrArg P.lines step.valid.1).trans (group_union _ _ step.valid.2.1)
    have wt : e.output.weight=(e.inputs.map BlockState.Store.weight).sum :=
      (congrArg P.weight step.valid.1).trans (group_weight _ _)
    constructor
    · intro p
      rw [ih.1,keys,mem_blockUnion,step.inputs]
      simp only [List.mem_cons,List.mem_append,List.mem_map]
      change (∃z,(z=x ∨ ∃a,a∈xs ∧ cache.get a=z) ∧ p∈z.lines) ∨ _ ↔ _
      grind
    · rw [ih.2,wt,step.inputs,List.map_cons,List.map_map,List.sum_cons,
        List.map_append,List.sum_append,Nat.add_assoc]
      rfl

def promoted (v : Tagged hs hp j) (past : Archived rep j) (p : Point) :=
  (journal v past p).result.final

def retired (v : Tagged hs hp j) := (plan (degree j) v.data.frame.epoch.head.ranks).retired

theorem retired_active {i} (hi : i∈retired v) : i∈v.data.frame.epoch.head.ranks.flatten := by
  rw [plan_partition (degree j)]
  exact List.mem_append_left _ (List.mem_append_left _ hi)

theorem promoted_data {s : Blocks.Work} (state : Blocks.State v db ids s m) (big : 256≤j)
    (ok : Postponed v past) (fresh : Fresh v past p) :
    let b := promoted v past p
    (∀q,q∈b.lines ↔ q=p ∨ ∃i∈retired v,q∈(past i).lines) ∧
      b.weight=1+((retired v).map fun i => (past i).weight).sum := by
  obtain ⟨lines,weight⟩ := values (schedule state big ok fresh)
  let P := BlockState.primary hs
  have same : (retired v).map (fun i => ((image v past).get i).weight) =
      (retired v).map (fun i => (past i).weight) := List.map_congr_left fun i hi => by
    rw [image_at (retired_active hi)]
  refine ⟨?_,weight.trans (congrArg₂ Nat.add (P.leaf_weight p) (congrArg List.sum same))⟩
  intro q
  rw [promoted,lines,show ((BlockState.primary hs).singleton p).ret.lines={p} from P.leaf_set p,
    Finset.mem_singleton]
  apply or_congr Iff.rfl
  exact exists_congr fun i => and_congr_right fun hi => by rw [image_at (retired_active hi)]

end Historical
end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Grove
