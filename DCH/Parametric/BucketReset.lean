module

public import DCH.Parametric.BucketPlacement
public import DCH.Parametric.SecondaryClear
import Mathlib.Tactic

/-! After unlinking an old bucket, one bulk sweep empties its resident
and zeros its insertion history. Other residents retain their credits. -/
@[expose] public section
noncomputable section
namespace DCH.IntervalTree.BucketMemory.Native
open PointerMachine HeapFrame Parametric Incidence Merger.Physical.BridgeCode
open ResidentFleet (Slot)
open Incremental.ResidentBase (Image emptyImage)
open scoped Classical

def reset : Routine 39 6 := .seq 38 ((Script.atom (.read 0 3 0) : Code).code 38) SecondaryHeader.clear

theorem reset_runs (s : Mem) {hp : VerticalHeap H cost} {c e D page point db m l u}
    (old : Joint c e D page point s.heap l m) (align : Aligned c page m db) (head : Ref.head u∈c.nodes.live)
    (ptr : s.reg 0=.ptr (c.nodes.address (.head u))) :
    ∃t b,reset.Runs s t (31+28*(m (page u)).image.points.card) s.size ∧
      Transition c e D page point s.heap t.heap m b ⟨l,Function.update db.heaps u (SecondaryStore.empty hp)⟩ ∧
      ResidentFleet.assets D b≤ResidentFleet.assets D m ∧ t.heap.keys=s.heap.keys\(m (page u)).image.rows := by
  obtain ⟨desc,rd,value⟩ := old.labels.heads u head
  let a := s.put 0 (.ptr (page u))
  have prep : (Script.atom (.read 0 3 0) : Code).exec s=some a := by simp [Script.exec,Atom.exec,ptr,rd,value,a]
  have hu := old.allocated _ head
  let v := m (page u)
  have slot := old.fleet.slots _ hu
  obtain ⟨t,run,new_,_,keys,rows,pub⟩ := SecondaryHeader.clear_runs a slot rfl
  have emptyRows : emptyImage.rows=∅ := rfl
  have emptyPts : emptyImage.points=∅ := rfl
  have age : SecondaryHeader.nextHistory true v.history emptyImage.points.card=0 := by simp [SecondaryHeader.nextHistory,SecondaryHeader.resetCount,emptyPts]
  let b := ResidentFleet.changed m (page u) emptyImage true
  have written : SecondaryHeader.At t.heap (page u) v.header emptyImage (SecondaryHeader.nextHistory true v.history emptyImage.points.card) := age ▸ new_
  have fr : ResidentFleet.Frame s.heap t.heap (SecondaryHeader.names v.image v.header) (SecondaryHeader.names emptyImage v.header) := by
    refine ⟨?_,?_⟩
    · rw [keys];ext j;simp [SecondaryHeader.names,emptyRows];tauto
    · intro j _ hj;simp [SecondaryHeader.names] at hj;exact rows j hj.1 hj.2
  obtain ⟨fleet,outer⟩ := old.fleet.update hu written fr
  have whole := old.resident fleet outer
  have credit := ResidentFleet.assets_update D m hu emptyImage true
  have zero : emptyImage.credit=0 := Incremental.ResidentBase.empty_credit
  rw [zero,Nat.add_zero] at credit
  have aligns : Aligned c page b ⟨l,Function.update db.heaps u (SecondaryStore.empty hp)⟩ := by
    refine ⟨align.injective,?_⟩
    intro j hj
    by_cases eq : j=u
    · subst j
      simp [b,ResidentCommands.summary,ResidentFleet.changed,emptyPts,contents,SecondaryStore.empty,Columns.Dictionary.contents,
        SecondaryHeader.nextHistory,SecondaryHeader.resetCount]
    · have ne : page j≠page u := fun h => eq (align.injective hj head h)
      simpa [b,ResidentCommands.summary,ResidentFleet.changed,contents,eq,ne] using align.slots j hj
  have funext_ {j} (hj : j∈D) (ne : j≠page u) {i} (hi : i∈(m j).region j) : i∉SecondaryHeader.names v.image v.header :=
    fun hx => Finset.disjoint_left.mp (old.fleet.apart j hj _ hu ne) hi (Finset.mem_insert_of_mem hx)
  refine ⟨t,b,(Routine.seq_runs 38 ((Script.atom (.read 0 3 0) : Code).sound 38 prep).1 run).mono (by change 1+1+(28+28*_)≤_;omega) (max_self _).le,
    ⟨whole,aligns,outer.extend (storage c),?_,?_,?_,?_,?_⟩,by change ResidentFleet.assets D (ResidentFleet.changed m _ emptyImage true)≤_;omega,keys⟩
  · intro j;by_cases eq : j=page u <;> simp [b,ResidentFleet.changed,eq]
  · intro j hj
    by_cases eq : j=page u
    · subst j;exact rows _ slot.distinct slot.resident_external
    · apply fr.rows _ (ResidentFleet.slot_live (old.fleet.slots _ hj) (Finset.mem_insert_self ..))
      exact funext_ hj eq (Finset.mem_insert_self ..)
  · intro j hj
    obtain ⟨row,read_,_⟩ := (old.fleet.slots _ hj).header
    by_cases eq : j=page u
    · subst j;rw [pub _ read_,read_];rfl
    · have member : (m j).header∈(m j).region j := by simp [ResidentFleet.Slot.region,SecondaryHeader.names]
      rw [fr.rows _ (Finmap.mem_of_lookup_eq_some read_) (funext_ hj eq member)]

  · intro j hj;exact Function.update_of_ne (hj _ head) ..
  · intro r hr
    have active : c.nodes.address r∈storage c := loc_mem c hr none
    exact outer.rows _ (storage_live old.registry active) (Finset.disjoint_left.mp old.apart active)

end DCH.IntervalTree.BucketMemory.Native
