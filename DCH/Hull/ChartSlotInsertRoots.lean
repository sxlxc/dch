module

public import DCH.Hull.ChartSlotShieldCarry
public import DCH.Merger.EndBridge
public import DCH.Parametric.AdditionStages
import Mathlib.Tactic

/-! New root chains are nonempty, and rank scheduling preserves every surviving old payload. -/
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

variable {v : Tagged hs hp j} {J K : Rows 9} {k : Rows 6}

theorem nonempty_chain {S : Finset Point} (ok : S.Nonempty) : UpperChain S≠[] := by
  obtain ⟨p,hp⟩ := ok
  obtain ⟨⟨a,ha,_⟩,_⟩ := Merger.vertex_span_of_inputs hp hp
  exact List.ne_nil_of_mem (mem_upperChain.mpr ha)

theorem filled (stage : Group.Stages hs m tab cache j ids seed events out js rs)
    (first_ : seed.lines.Nonempty) : out.lines.Nonempty ∧ ∀e∈events,e.chain≠[] := by
  induction stage with
  | stop => exact ⟨first_,by simp⟩
  | @more _ _ seed e _ _ _ _ _ visit_ _ ih =>
    have yes : e.output.lines.Nonempty := by
      obtain ⟨p,hp⟩ := first_
      refine ⟨p,?_⟩
      rw [visit_.valid.2.2.2.2]
      exact Finset.mem_biUnion.mpr ⟨seed.lines, List.mem_toFinset.mpr
        (List.mem_map.mpr ⟨seed,visit_.inputs ▸ List.mem_cons_self,rfl⟩),hp⟩
    obtain ⟨result,tail⟩ := ih yes
    refine ⟨result,?_⟩
    intro a ha
    rcases List.mem_cons.mp ha with rfl|hit
    · rw [visit_.valid.2.2.2.1];exact nonempty_chain yes
    · exact tail _ hit

theorem added_shape (v : Tagged hs hp j) (p : Point) (big room fresh_)
    {s : Blocks.Work} (state : Blocks.State v db ids s m) {r : Route (epochHeight j)}
    (carried : (plan (degree j) v.data.frame.epoch.head.ranks).retired++
      v.data.frame.epoch.head.free=r::(v.add p big room fresh_).ret.data.frame.epoch.head.free) :
    let f := v.data.frame.epoch.head
    let step := v.data.frame.add p big room fresh_
    let dest := (v.add p big room fresh_).ret.data.frame.epoch.head
    UpperChain (dest.blocks.get r).lines≠[] ∧
      (∀c∈added p step.data.primary.births,c.2≠[]) ∧
      (∀u∈dest.ranks.flatten,u≠r → u∈f.ranks.flatten ∧ dest.blocks.get u=f.blocks.get u) := by
  let f := v.data.frame.epoch.head
  let step := v.data.frame.add p big room fresh_
  let dest := (v.add p big room fresh_).ret.data.frame.epoch.head
  let q := plan (degree j) f.ranks
  obtain ⟨stage,_⟩ := tagged_stages v p big room fresh_ state
  have one : (((BlockState.primary hs).singleton p).ret.lines).Nonempty := by
    rw [show ((BlockState.primary hs).singleton p).ret.lines={p} from
      (BlockState.primary hs).leaf_set p];simp
  obtain ⟨alive,changes⟩ := filled stage one
  obtain ⟨a,choice,pick,ranks,_⟩ := Slot.tagged_choice v p big room fresh_
  have same := (List.cons.inj (carried.symm.trans pick)).1
  subst a
  obtain ⟨source,head,_⟩ := add_origin hs v.data.frame.store (degree j) (rankBudget j)
    p step.data step.returned
  have eq : step.data.primary.head=dest := head.trans (congrArg Catalog.Store.head step.updated)
  have output := choice.payload
  change step.data.primary.head.blocks.get r=_ at output
  rw [eq] at output
  refine ⟨?_,?_,?_⟩
  · change UpperChain (dest.blocks.get r).lines≠[]
    rw [output];exact nonempty_chain alive
  · intro c hc
    rcases List.mem_cons.mp hc with rfl|hit
    · simp
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp hit
    exact changes e he
  · have rows := head_insert_blocks hs f (degree j) p step.data.primary source
      v.data.frame.epoch.valid.1.distinct
    change dest.ranks=q.finish r at ranks
    rw [eq,ranks,flatten_finish,List.map_cons] at rows
    have agree := List.map_inj_left.mp (List.cons.inj rows).2
    intro u hu ne
    change u∈dest.ranks.flatten at hu
    rw [ranks,flatten_finish] at hu
    have rest := (List.mem_cons.mp hu).resolve_left ne
    refine ⟨?_,agree _ rest⟩
    change u∈f.ranks.flatten
    rw [plan_partition (degree j) f.ranks,List.append_assoc]
    exact List.mem_append_right _ rest

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Lift
