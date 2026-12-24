module

public import DCH.Merger.Machine.CreationTables
public import DCH.Merger.TaggedDamage
import Mathlib.Tactic

/-! Uniqueness and change bounds on the labels of the actual linked rows
produced by static construction, across either public replacement. -/

@[expose] public section
noncomputable section
namespace DCH.Merger.Physical
open Overlay EventLinks PointerMachine FingerTree.Code
open scoped Classical

def CreationTables.labels {I : Inputs} {h : Storage} {out : List ℕ} (t : CreationTables I h out) :=
  (t.incoming.map Prod.snd ++ t.outgoing.map Prod.snd).toFinset

theorem CreationTables.labels_eq {I : Inputs} {h : Storage} {out : List ℕ} (t : CreationTables I h out) :
    t.labels=I.eventSet := by
  apply Finset.ext
  intro z
  change z ∈ (t.incoming.map Prod.snd ++ t.outgoing.map Prod.snd).toFinset ↔ z ∈ (sortedEvents I.left I.right).1.toFinset
  rw [t.leftOrder,t.rightOrder]
  cases dir : mirrored z.tag <;> simp [EventLinks.direction,dir]

/-- Each genuine directed crossing is represented by exactly one linked
row in its own sweep direction. Both bridge locators are read from the
final heap. -/
theorem CreationTables.unique_record {I : Inputs} {h : Storage} {out : List ℕ} (t : CreationTables I h out)
    (valid : I.Legal) (gp : GeneralPosition I.points) (dis : Disjoint I.left.toFinset I.right.toFinset)
    (z : Tagged) : z.Genuine I.left.toFinset I.right.toFinset ↔
      ∃! i, (i,z) ∈ (if mirrored z.tag then t.incoming else t.outgoing) ∧
        NativePartners.Linked h t.routing.loc I.left.toFinset I.right.toFinset (mirrored z.tag) i z := by
  have simple (d : Bool) : ((if d then t.incoming else t.outgoing).map Prod.snd).Nodup := by
    have nd := direction_nodup gp dis d
    rw [←valid.1,←valid.2] at nd
    cases d <;> simp [t.leftOrder,t.rightOrder,nd]
  constructor
  · intro hz
    obtain ⟨i,hi⟩ := (t.records z).mp hz
    refine ⟨i,hi,fun j hj => ?_⟩
    have eq : (j,z)=(i,z) := List.inj_on_of_nodup_map (simple (mirrored z.tag)) hj.1 hi.1 rfl
    exact congrArg Prod.fst eq
  · intro hx
    exact (t.records z).mpr hx.exists

/-- These are changes of unique record labels. The result does not
bound the work of updating the machine or retaining unchanged addresses. -/
theorem CreationTables.replacement_damage {I : Inputs} {d : Bool} {p : Point} {L : List Point}
    {h k : Storage} {xs ys : List ℕ} (t : CreationTables I h xs) (u : CreationTables (I.replace d p L) k ys)
    (valid : I.Legal) (rep : LegalReplace I d p L) (before : GeneralPosition I.points)
    (after : GeneralPosition (I.replace d p L).points) (oldDis : Disjoint I.left.toFinset I.right.toFinset)
    (newDis : Disjoint (I.replace d p L).left.toFinset (I.replace d p L).right.toFinset) :
    (t.labels \ u.labels).card ≤ 12 ∧ (u.labels \ t.labels).card ≤ 2*L.length+14 := by
  rw [t.labels_eq,u.labels_eq]
  exact rep.tagged_damage valid before after oldDis newDis

end DCH.Merger.Physical
