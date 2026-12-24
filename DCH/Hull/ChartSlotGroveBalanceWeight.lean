module

public import DCH.Hull.ChartSlotGroveBottomMass
import Mathlib.Tactic

/-! Equal historical weights across each rank of a multiway carry. -/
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

namespace Balance
open IntervalTree
open Merger.Physical.BridgeCode (Script Atom ops assign)
open Buckets (Config)
variable {c : Config} {p : Point} {v : Tagged hs hp j} {s : Desk}
  {g : Point → ℕ} {book next after : Rows 6} {slot : Word} {ps : List Point}



/-- Historical weights include all deletions. Each level consists of blocks
of equal weight, even when their current sets have different cardinalities. -/
def Levelled {K : Type} (weight : K → ℕ) (g n : ℕ) : List (List K) → Prop
  | [] => True
  | b::bs => (∀x∈b,weight x=n) ∧ b.length<g ∧ Levelled weight g (g*n) bs

variable {K : Type} {P : Kinetic.Primary K} {g n : ℕ}

theorem equal_sum {xs : List K} (same : ∀x∈xs,P.weight x=n) :
    (xs.map P.weight).sum=xs.length*n := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.map_cons,List.sum_cons,same _ List.mem_cons_self,
      ih (fun _ h => same _ (.tail _ h)),List.length_cons,Nat.succ_mul,Nat.add_comm]

theorem group_mass {x : K} {b : List K} (hx : P.weight x=n)
    (full : b.length+1=g) (same : ∀y∈b,P.weight y=n) :
    P.weight (Kinetic.group P (x::b)).ret=g*n := by
  rw [group_weight,List.map_cons,List.sum_cons,hx,equal_sum same,←full,Nat.succ_mul,Nat.add_comm]

theorem Levelled.carry {x : K} {bs : List (List K)} (prior : Levelled P.weight g n bs)
    (hx : P.weight x=n) (large : 2≤g) :
    Levelled P.weight g n (Kinetic.carry P g x bs).buckets := by
  induction bs generalizing x n with
  | nil =>
    simp [Kinetic.carry,Levelled,hx]
    omega
  | cons b bs ih =>
    obtain ⟨same,cap,tail⟩ := prior
    rw [Kinetic.carry]
    split
    · refine ⟨?_,by simpa,tail⟩
      intro a ha
      rcases List.mem_cons.mp ha with rfl|h
      · exact hx
      exact same a h
    · refine ⟨by simp,by simp;omega,ih tail (group_mass hx (by omega) same)⟩

def Uniform (f : Head rep h) (g : ℕ) :=
  Levelled BlockState.Store.weight g 1 (rankData f.blocks.get f.ranks)

theorem Uniform.add (f : Head rep h) (p : Point) (z : Insertion rep h)
    (raw : (f.insert hs g p).ret=some z) (nd : (f.ranks.flatten++f.free).Nodup)
    (large : 2≤g) (old : Uniform f g) : Uniform z.head g := by
  let P := BlockState.primary hs
  let x := (P.singleton p).ret
  let prog := plan g f.ranks
  let dest := (Kinetic.carry P g x (rankData f.blocks.get f.ranks)).entry
  have ⟨project,complete,_,_⟩ := readJournal_ok hs g 0 f.blocks x f.ranks
  have final := complete.trans (journal_final hs g 0 x _)
  dsimp only [x,P] at project final
  obtain ⟨r,chosen⟩ := Slot.choice f p z raw
  have state : z.head.blocks=(Layer.putBlock P f.blocks prog.retired r dest).ret := by
    simp only [Head.insert,project,chosen.pick,final,Option.some.injEq] at raw
    exact (congrArg (fun y : Insertion rep h => y.head.blocks) raw).symm
  rw [Uniform,state,chosen.ranks,(finish_valid P g f.blocks x f.ranks f.free nd r _ chosen.pick).1]
  exact Levelled.carry (P:=P) old (P.leaf_weight p) large

theorem Levelled.congr {ι : Type} {f f' : ι → K} {w : K → ℕ} {rs : List (List ι)}
    (old : Levelled w g n (rankData f rs)) (same : ∀i,w (f' i)=w (f i)) :
    Levelled w g n (rankData f' rs) := by
  induction rs generalizing n with
  | nil => trivial
  | cons r rs ih =>
    obtain ⟨first,len,tail⟩ := old
    refine ⟨?_,?_,ih tail⟩
    · intro a ha
      obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ha
      rw [same]
      exact first _ (List.mem_map_of_mem hi)
    · simpa using len

theorem Uniform.erase (f : Head rep h) (own : f.Owned)
    (i : Address) (z : Deletion rep h) (raw : (f.erase hs own i).ret=some z)
    (old : Uniform f g) : Uniform z.head g := by
  obtain ⟨ranks,_,others⟩ := head_erase f own i z raw
  rw [Uniform,ranks]
  apply Levelled.congr old
  intro u
  by_cases same : u=z.slot
  · subst u
    rw [erased_slot f own i z raw]
    exact (BlockState.eraseCall hs _ _).property.weight
  rw [others _ same]

theorem Uniform.history {U : Type} {E : ℕ→ℕ} {A : Instance U E} {point tag}
    {s : Dynamic hs A hp point tag j} {ps n cs time prim}
    (tr : Dynamic.CostTrace s ps n cs time prim) : Uniform s.outer.epoch.head (degree j) := by
  induction tr with
  | start =>
    exact ⟨⟩
  | @add a ps n cs time prim prior p big room fresh_ ticket ih =>
    let z := a.outer.add p big room fresh_
    obtain ⟨raw,head,_⟩ := add_origin hs a.outer.store (degree j) (rankBudget j) p z.data z.returned
    have eq : z.data.primary.head=z.after.epoch.head :=
      head.trans (congrArg Catalog.Store.head z.updated)
    change Uniform z.after.epoch.head (degree j)
    rw [←eq]
    exact Uniform.add a.outer.epoch.head p _ raw a.outer.epoch.valid.1.distinct
      (Nat.pow_le_pow_right (by decide : 0<2) (epoch_scales big).1) ih
  | @erase a ps n cs time prim prior i cell lookup alive big mon ih =>
    let z := a.outer.erase i cell lookup alive big mon
    obtain ⟨raw,head,_⟩ := remove_origin hs a.outer.store (rankBudget j) a.outer.epoch.valid.2.2
      i z.data z.returned
    have eq : z.data.primary.head=z.after.epoch.head :=
      head.trans (congrArg Catalog.Store.head z.updated)
    change Uniform z.after.epoch.head (degree j)
    rw [←eq]
    exact Uniform.erase a.outer.epoch.head a.outer.epoch.valid.2.2 i _ raw ih

theorem uniform (v : Tagged hs hp j) : Uniform v.data.frame.epoch.head (degree j) := by
  obtain ⟨s,_,_,_,_,_,frame,tr,_⟩ := v.data.history
  rw [←frame]
  exact Uniform.history tr.plain


end Balance
end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Lift
