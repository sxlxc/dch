module

public import DCH.Parametric.BucketNativeEdit
public import DCH.IntervalTree.BucketErase
import Mathlib.Tactic

/-! Native resident edits implement the membership and history transitions
of the bootstrap buckets even if their balanced trees have different shapes. -/
@[expose] public section
noncomputable section
namespace DCH.IntervalTree.BucketMemory.Native
open PointerMachine HeapFrame Parametric Incidence
open Registry.Native (Directory)
open ResidentFleet (Slot)
open Incremental.ResidentBase (legal edited)
open scoped Classical

structure Aligned (c : Directory) (page : ℕ→ℕ) (m : ℕ→Slot) (db : State H) : Prop where
  injective : Set.InjOn page {u | Ref.head u∈c.nodes.live}
  slots : ∀u,Ref.head u∈c.nodes.live → ResidentCommands.summary m (page u)=(contents db u,(db.heaps u).epoch.history)

def editState (hp : VerticalHeap H cost) (point : ℕ→Point) (db : State H) (erase : Bool) (i u : ℕ) : State H :=
  ⟨(Registry.edit .actual db.links i (ownerAfter erase u)).ret,Function.update db.heaps u
    ((if erase then SecondaryStore.erase hp (db.heaps u) (point i) else SecondaryStore.put hp (db.heaps u) (point i)).ret)⟩

theorem put_epoch {hp : VerticalHeap H cost} {s : SecondaryStore.State H} (valid : s.Valid hp) (p : Point)
    (free : p∉Columns.Dictionary.contents s.members) : (SecondaryStore.put hp s p).ret.epoch=s.epoch.insert := by
  have miss := mt (SecondaryStore.lookup_ok p s.members valid.1).1.mp free
  simp [SecondaryStore.put,miss,SecondaryStore.insert]

theorem erase_epoch (hp : VerticalHeap H cost) (s : SecondaryStore.State H) (p : Point) :
    (SecondaryStore.erase hp s p).ret.epoch=s.epoch.delete := by unfold SecondaryStore.erase;split <;> rfl

def UniqueAt (point : ℕ→Point) (db : State H) (i : ℕ) :=
  ∀j,db.links.actual.owner j≠none → point j=point i → j=i

theorem absent {hp : VerticalHeap H cost} {point db i} (valid : Valid hp point db) (fresh : db.links.actual.owner i=none)
    (unique : UniqueAt point db i) (u : ℕ) : point i∉contents db u := by
  intro hit;obtain ⟨j,own,eq⟩ := (valid.2.2 _ _).mp hit
  have same := unique j (by simp [own]) eq
  subst j;rw [fresh] at own;contradiction

theorem Aligned.after {hp : VerticalHeap H cost} {s t : Mem} {c e D page point db m b erase u i k}
    (valid : Valid hp point db) (align : Aligned c page m db)
    (updated : Change s t erase c e D page point db.links m b u i k) (active : Ref.head u∈c.nodes.live)
    (allowed : legal erase (point i) (contents db u)) : Aligned c page b (editState hp point db erase i u) := by
  refine ⟨align.injective,?_⟩
  intro j inside
  rw [updated.summary]
  by_cases eq : j=u
  · subst j
    simp only [ResidentCommands.advance,Function.update_self,align.slots u active,editState,contents,Function.update_self]
    have vf := valid.2.1 u
    have count := vf.2.1
    cases erase with
    | false =>
      have free : point i∉Columns.Dictionary.contents (db.heaps u).members := allowed
      have change := (SecondaryStore.put_ok hp (db.heaps u) vf (point i)).2.1
      simp only [Bool.false_eq_true,ite_false,edited,SecondaryHeader.nextHistory,change,put_epoch vf _ free,Rebuild.Epoch.insert]
    | true =>
      have hit : point i∈Columns.Dictionary.contents (db.heaps u).members := allowed
      have change := (SecondaryStore.erase_ok hp vf (point i) hit).2.1
      simp only [ite_true,edited,change,erase_epoch,Finset.card_erase_of_mem hit,count]
      exact congrArg (Prod.mk _) (SecondaryHeader.epoch_history (db.heaps u).epoch true)
  · have ne : page j≠page u := fun h => eq (align.injective inside active h)
    simpa [ResidentCommands.advance,ne,editState,contents,eq] using align.slots j inside

theorem editState_place (hp : VerticalHeap H cost) (point : ℕ→Point) (db : State H) (i u : ℕ) :
    editState hp point db false i u=(BucketMemory.place hp point db i (some u)).ret := rfl

theorem editState_erase (hp : VerticalHeap H cost) (point : ℕ→Point) (db : State H) (i u : ℕ) (own : db.links.actual.owner i=some u) :
    editState hp point db true i u=(BucketMemory.erase hp point db i).ret := by simp [editState,BucketMemory.erase,ownerAfter,own]

end DCH.IntervalTree.BucketMemory.Native
