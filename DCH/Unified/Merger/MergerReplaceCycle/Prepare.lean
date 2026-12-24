module

public import DCH.Unified.Merger.MergerReplaceCycle.Exchange
public import DCH.Unified.Merger.MergerReplaceCycle.Visibility
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.MergerReplaceCycle.Shared
open PointerMachine HeapFrame DCH.Merger DCH.Merger.Physical DCH.Unified.JoinDelete
open DCH.JoinDelete.Physical (Directory)
open MergerReplace Splice CertRefine
open FingerTree24Mut (Step)
open scoped Classical

variable {a b : Cut} {h f : Rows 10}

/-- The public occurrence may be on either source. -/
structure Pair (a b : Cut) (h : Rows 10) (base pub : ℕ) : Prop extends Twin a b h where
  firstBase : a.old 0 = .ptr base
  secondBase : b.old 0 = .ptr base
  tagged : ∃ r x, h.lookup a.cache = some r ∧ r 0 = .scalar x
  firstField : a.field ≠ 5
  secondField : b.field ≠ 5
  away : b.parent ≠ a.cache
  publicAddr : pub = a.victim ∨ pub = b.victim

/-- Once the hidden occurrence is selected, the ordinary splice can
release it and the edited cache. The opposite chain keeps the public shell. -/
structure Ready (a b c : Cut) (h g : Rows 10) (pub : ℕ) : Prop where
  stored : c.Stored g
  keys : g.keys = h.keys
  field : c.field = a.field
  cache : c.cache = a.cache
  successor : c.old 1 = a.old 1
  hidden : (pub = a.victim ∧ c.victim = b.victim) ∨
    (pub = b.victim ∧ c.victim = a.victim)
  preserves : ∀ i k n, Keeps h h i k n → Keeps g g i k n
  opposite : ∀ xs, (∃ r, (c.after g xs).lookup b.parent = some r ∧ r b.field = .ptr pub) ∧
    ∃ r, (c.after g xs).lookup pub = some r ∧ r 1 = b.old 1 ∧ r 2 = .ptr b.cache ∧
      r 6 = b.old 6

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

def prepare (i j : Fin 10) : CertRefine.Program :=
  ifEq 0 11 ((exchange i j).toRoutine 8) ((Step.copy 11 0).toRoutine 8)

theorem prepare_runs (pair : Pair a b h base pub) (heap : s.heap = h ∪ f)
    (ports : Ports s a b) (cur : s.reg 0 = .ptr pub) :
    ∃ u c g, (prepare a.field b.field).Runs s u 26 s.size ∧ Ready a b c h g pub ∧
      u.heap = g ∪ f ∧ u.reg 0 = .ptr c.victim ∧ u.reg 1 = s.reg 1 ∧
      u.reg 9 = s.reg 9 ∧ u.reg 10 = .ptr c.parent := by
  rcases pair.publicAddr with rfl | rfl
  · obtain ⟨u,run,hu,ptr,packet,root,prev⟩ := exchange_runs pair.toTwin heap ports
    exact ⟨u,_,_,(ifEq_true (cur.trans ports.x.symm) run).mono le_rfl (max_le le_rfl le_rfl),swapped pair,hu,ptr,packet,root,prev⟩
  have ne : s.reg 0 ≠ s.reg 11 := by simp [cur,ports.x,pair.distinct.symm]
  let u := s.put 0 (s.reg 11)
  have run : ((Step.copy 11 0).toRoutine 8).Runs s u 25 s.size :=
    (Step.sound _ _ rfl).1.mono (by decide) le_rfl
  exact ⟨u,a,h,(ifEq_false ne run).mono le_rfl (max_le le_rfl le_rfl),unchanged pair,heap,by simp +decide [u,Store.put,ports.x,ports.left]⟩

end DCH.Unified.Merger.MergerReplaceCycle.Shared
