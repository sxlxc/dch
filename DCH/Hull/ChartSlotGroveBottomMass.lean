module

public import DCH.Hull.ChartSlotOwnerBottom
import Mathlib.Tactic

/-! The bottom rank consists of weight-one blocks. Each promoted slot has weight at least two even after its block loses every line. -/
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


structure BottomMass (f : Head rep h) : Prop where
  low : ∀u∈f.ranks.headD [],(f.blocks.get u).weight=1
  high : ∀u∈f.ranks.tail.flatten,1<(f.blocks.get u).weight

theorem carry_mass_mono {K : Type} (P : Kinetic.Primary K) (g : ℕ)
    (x : K) (bs : Buckets K) :
    P.weight x≤P.weight (Kinetic.carry P g x bs).entry := by
  induction bs generalizing x with
  | nil => exact le_rfl
  | cons b bs ih =>
    rw [Kinetic.carry]
    split
    · exact le_rfl
    · refine le_trans ?_ (ih (Kinetic.group P (x::b)).ret)
      rw [group_weight,List.map_cons,List.sum_cons]
      exact Nat.le_add_right ..

theorem BottomMass.add (f : Head rep h) (p : Point) (z : Insertion rep h) (g : ℕ)
    (raw : (f.insert hs g p).ret=some z) (nd : (f.ranks.flatten++f.free).Nodup)
    (large : 2≤g) (old : BottomMass f) : BottomMass z.head := by
  obtain ⟨r,chosen⟩ := Slot.choice f p z raw
  have rows := head_insert_blocks hs f g p z raw nd
  rw [chosen.ranks,flatten_finish,List.map_cons] at rows
  obtain ⟨payload,tail⟩ := List.cons.inj rows
  have prior := List.map_inj_left.mp tail
  let P := BlockState.primary hs
  have one := P.leaf_weight p
  obtain ⟨low,high⟩ := old
  cases ranks : f.ranks with
  | nil =>
    constructor
    · intro u mem
      simp [chosen.ranks,ranks,plan,Plan.finish] at mem
      subst u; rw [payload,ranks];exact one
    · simp [chosen.ranks,ranks,plan,Plan.finish]
  | cons b bs =>
    rw [ranks,List.headD_cons] at low
    rw [ranks,List.tail_cons] at high
    by_cases lt : b.length+1<g
    · constructor
      · intro u mem
        rw [chosen.ranks,ranks,plan,ite_eq_left lt] at mem
        rcases List.mem_cons.mp mem with rfl|m
        · rw [payload,ranks,rankData,List.map_cons,Kinetic.carry,List.length_map,ite_eq_left lt]
          exact one
        rw [prior u (by simp [ranks,plan,lt,m])]
        exact low u m
      · intro u mem
        rw [chosen.ranks,ranks,plan,ite_eq_left lt] at mem
        change u∈bs.flatten at mem
        rw [prior u (by simp [ranks,plan,lt,mem])]
        exact high u mem
    constructor
    · simp [chosen.ranks,ranks,plan,lt,Plan.finish,List.replicate_succ]
    intro u hu
    simp only [chosen.ranks,ranks,plan,ite_eq_right lt,Plan.finish,List.replicate_succ,
      List.cons_append,List.tail_cons] at hu
    change u∈((plan g bs).finish r).flatten at hu
    rw [flatten_finish] at hu
    rcases List.mem_cons.mp hu with rfl|mem
    · rw [payload,ranks,rankData,List.map_cons,Kinetic.carry,List.length_map,ite_eq_right lt]
      let leaf := (P.singleton p).ret
      refine lt_of_lt_of_le ?_ (carry_mass_mono P g
        (Kinetic.group P (leaf::b.map f.blocks.get)).ret (rankData f.blocks.get bs))
      cases b with
      | nil => simp at lt;omega
      | cons t ts =>
        have wt : P.weight (f.blocks.get t)=1 := low _ List.mem_cons_self
        rw [group_weight,List.map_cons,List.map_cons,List.map_cons,List.sum_cons,List.sum_cons,wt]
        unfold leaf;rw [one];omega
    rw [prior u (by rw [ranks,plan,ite_eq_right lt];exact mem)]
    apply high
    rw [plan_partition g bs,List.append_assoc]
    exact List.mem_append_right _ mem

theorem BottomMass.erase (f : Head rep h) (own : f.Owned)
    (i : Address) (z : Deletion rep h) (raw : (f.erase hs own i).ret=some z)
    (old : BottomMass f) : BottomMass z.head := by
  obtain ⟨ranks,_,others⟩ := head_erase f own i z raw
  have same (u) : (z.head.blocks.get u).weight=(f.blocks.get u).weight := by
    by_cases same : u=z.slot
    · subst u; rw [erased_slot f own i z raw]
      exact (BlockState.eraseCall hs _ _).property.weight
    rw [others _ same]
  constructor
  · intro u hu; rw [ranks] at hu; rw [same];exact old.low u hu
  · intro u hu; rw [ranks] at hu; rw [same];exact old.high u hu

theorem BottomMass.history {U : Type} {E : ℕ→ℕ} {A : Instance U E} {point tag}
    {s : Dynamic hs A hp point tag j} {ps n cs time prim}
    (tr : Dynamic.CostTrace s ps n cs time prim) : BottomMass s.outer.epoch.head := by
  induction tr with
  | start =>
    constructor <;> intro u h <;> exact (List.not_mem_nil h).elim
  | @add a ps n cs time prim prior p big room fresh_ ticket ih =>
    let z := a.outer.add p big room fresh_
    obtain ⟨raw,head,_⟩ := add_origin hs a.outer.store (degree j) (rankBudget j) p z.data z.returned
    have eq : z.data.primary.head=z.after.epoch.head :=
      head.trans (congrArg Catalog.Store.head z.updated)
    change BottomMass z.after.epoch.head
    rw [←eq]
    exact BottomMass.add a.outer.epoch.head p _ (degree j) raw a.outer.epoch.valid.1.distinct
      (Nat.pow_le_pow_right (by decide : 0<2) (epoch_scales big).1) ih
  | @erase a ps n cs time prim prior i cell lookup alive big mon ih =>
    let z := a.outer.erase i cell lookup alive big mon
    obtain ⟨raw,head,_⟩ := remove_origin hs a.outer.store (rankBudget j) a.outer.epoch.valid.2.2
      i z.data z.returned
    have eq : z.data.primary.head=z.after.epoch.head :=
      head.trans (congrArg Catalog.Store.head z.updated)
    change BottomMass z.after.epoch.head
    rw [←eq]
    exact BottomMass.erase a.outer.epoch.head a.outer.epoch.valid.2.2 i _ raw ih

theorem bottom_mass (v : Tagged hs hp j) : BottomMass v.data.frame.epoch.head := by
  obtain ⟨s,_,_,_,_,_,frame,tr,_⟩ := v.data.history
  rw [←frame]
  exact BottomMass.history tr.plain

theorem rank_positive (v : Tagged hs hp j) (p : Point) (live : p∈v.data.live)
    (high : ¬rankZero v p live) :
    1<(v.data.frame.epoch.head.blocks.get (Slot.target v p live)).weight := by
  apply (bottom_mass v).high
  have hit := Slot.target_active v p live
  unfold rankZero at high
  cases eq : v.data.frame.epoch.head.ranks with
  | nil => rw [eq] at hit;exact (List.not_mem_nil hit).elim
  | cons b bs =>
    rw [eq] at high hit
    exact (List.mem_append.mp hit).resolve_left high

end Owner
end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Lift
