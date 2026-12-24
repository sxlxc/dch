module

public import DCH.Unified.Merger.DirectLinks.Choose
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DirectLinks
open PointerMachine HeapFrame DCH.Merger DCH.Merger.Physical DCH.Unified.JoinDelete
open DCH.JoinDelete.Physical (Directory)
open MergerReplace CertRefine PerturbCmp PhysMergerImpl
open FingerTree24Mut (Step)
open scoped Classical

open Splice MergerReplaceCycle.Shared
variable {a b : Cut} {h f : Rows 10}
variable {base pub : ℕ} {s : Mem}

private theorem swapped (pair : Pair a b h base a.victim) :
    Ready a b (exchanged a b) h (crossed a b h) a.victim := by
  have z := pair.toTwin
  refine ⟨z.stored,z.keys,rfl,rfl,by simp [exchanged,retiring],.inl ⟨rfl,rfl⟩,?_,?_⟩
  · intro i k n old miss
    rw [← Finmap.mem_keys,z.keys,Finmap.mem_keys] at miss
    exact cross_keeps z pair.firstField pair.secondField old miss
  intro xs
  refine ⟨z.incoming xs pair.away,survivor a b,?_,by simp [survivor,z.other.data]⟩
  simp only [Cut.after,exchanged,Finmap.lookup_insert_of_ne _ z.edited.left.symm,
    Finmap.lookup_erase_ne z.distinct,Finmap.lookup_erase_ne z.edited.distinct,z.public_row]

private theorem unchanged (pair : Pair a b h base b.victim) :
    Ready a b a h h b.victim := by
  have z := pair.toTwin
  refine ⟨z.edited,rfl,rfl,rfl,rfl,.inr ⟨rfl,rfl⟩,fun _ _ _ old => old,?_⟩
  intro xs
  refine ⟨?_,b.old,?_,rfl,z.other.data,rfl⟩
  · by_cases e : a.parent = b.parent
    · have same := z.edited.parent
      rw [e,z.other.parent] at same
      rw [Cut.after,e]
      exact ⟨_,Finmap.lookup_insert _,(Function.update_of_ne (z.slot e).symm ..).trans
        (by rw [← Option.some.inj same,z.other.target])⟩
    exact ⟨b.before,by rw [Cut.after,Finmap.lookup_insert_of_ne _ (Ne.symm e),
      Finmap.lookup_erase_ne z.right,Finmap.lookup_erase_ne pair.away,z.other.parent],z.other.target⟩
  rw [Cut.after,Finmap.lookup_insert_of_ne _ z.left.symm,Finmap.lookup_erase_ne z.distinct.symm,
    Finmap.lookup_erase_ne z.cache,z.other.victim]

theorem prepare_parent (pair : Pair a b h base pub) (heap : s.heap = h ∪ f)
    (ports : Ports s a b) (cur : s.reg 0 = .ptr pub) :
    ∃ u c g, (prepare a.field b.field).Runs s u 26 s.size ∧ Ready a b c h g pub ∧ c.parent = a.parent ∧
      u.heap = g ∪ f ∧ u.reg 0 = .ptr c.victim ∧ u.reg 1 = s.reg 1 ∧
      u.reg 9 = s.reg 9 ∧ u.reg 10 = .ptr c.parent := by
  rcases pair.publicAddr with rfl | rfl
  · obtain ⟨u,run,hu,ptr,packet,root,prev⟩ := exchange_runs pair.toTwin heap ports
    exact ⟨u,_,_,(ifEq_true (cur.trans ports.x.symm) run).mono le_rfl (max_le le_rfl le_rfl),swapped pair,rfl,hu,ptr,packet,root,prev⟩
  have ne : s.reg 0 ≠ s.reg 11 := by simp [cur,ports.x,pair.distinct.symm]
  let u := s.put 0 (s.reg 11)
  have run : ((Step.copy 11 0).toRoutine 8).Runs s u 25 s.size :=
    (Step.sound _ _ rfl).1.mono (by decide) le_rfl
  exact ⟨u,a,h,(ifEq_false ne run).mono le_rfl (max_le le_rfl le_rfl),unchanged pair,rfl,heap,by simp +decide [u,Store.put,ports.x,ports.left]⟩

end DCH.Unified.Merger.DirectLinks
