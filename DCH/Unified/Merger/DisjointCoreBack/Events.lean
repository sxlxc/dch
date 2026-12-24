module
public import DCH.Unified.Merger.DisjointCoreBack.Work
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreBack
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore
open TieBookWrapper (Heap Row Mem Micro Split)
open FingerTree24Mut (Step)
open MergerBands
open scoped Classical

open GuardWindowBridge Schedule DisjointCoreFront PerturbCmp Filter

structure ScheduleAt (es : List Event) (t : Params) (A B : Inputs) : Prop where
  rows : ∃ (label : Event → Point) (moved : Finset Point),
    (∀ e ∈ es, (label e).1 = e.query.z.evalX t) ∧
    (es.map label).Pairwise (fun a b => a.1 ≤ b.1) ∧ (es.map label).Nodup ∧
    ((es.map label).toFinset : Set Point) = (B.equalities \ A.equalities) ∪ (moved : Set Point) ∧
    (moved : Set Point) ⊆ B.equalities ∧ moved.card ≤ 6

theorem schedule_bound {I J : Inputs} {K G : Finset Point} {q : Point} {side flip : Bool}
    {L : List Point} {es : List Event} (e : PerturbedEdit I K side q L J G flip)
    (a : ∀ᶠ t in levels, ScheduleAt es t (painted t I K) (painted t J G)) :
    es.length ≤ 2*L.length+12 := by
  obtain ⟨t,⟨label,moved,_,_,nd,eq,_,lim⟩,step,_,len,_⟩ := (a.and e.geometry).exists
  have edit := step.edit
  have gp := step.after
  have sep := step.apart'
  rw [← step.result] at eq gp sep
  obtain ⟨_,born,_,set,_,cap⟩ := edit.equality_damage step.legal step.before gp step.apart sep
  have labels : (es.map label).toFinset = born ∪ moved := by
    apply Finset.coe_injective
    rw [eq,Finset.coe_union,set]
  have card := congrArg Finset.card labels
  rw [List.toFinset_card_of_nodup nd,List.length_map] at card
  have := Finset.card_union_le born moved
  omega

end DCH.Unified.Merger.DisjointCoreBack
