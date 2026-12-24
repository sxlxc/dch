module

public import DCH.Unified.Merger.PosState.Convert
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PosState
open PointerMachine HeapFrame DCH.Merger DCH.Merger.Physical DCH.Unified.JoinDelete
open DCH.JoinDelete.Physical (Directory)
open MergerReplace CertRefine DirectLinks
open FingerTree24Mut (Step)
open scoped Classical

namespace Marks

/-- One undo record per write, including repeated visits to shared bases. -/
inductive Log (f : Rows 10) : Rows 10 → Word → ℕ → Prop where
  | empty : Log f f .nil 0
  | push {g w n b r i} (old : Log f g w n) (read : g.lookup b = some r)
      (free : i ∉ g) (v : Word) :
      Log f ((g.insert b (Function.update r 2 v)).insert i
        (directoryRow (.ptr b) (r 2) w)) (.ptr i) (n+1)

def pop : Step 16 10 := .seqList [.read 4 0 1,.read 4 1 2,.read 4 2 3,
  .free 4,.write 1 2 2,.copy 3 4]

def restore : CertRefine.Program := repeatWhileNeq 4 8 8 (pop.toRoutine 8)

variable {h f g : Rows 10} {w : Word} {n : ℕ} {s : Mem}

theorem Log.sub (a : Log f g w n) : ∀ i ∈ f, i ∈ g := by
  induction a with
  | empty => exact fun _ m => m
  | push _ _ _ _ ih =>
    exact fun i m => Finmap.mem_insert.mpr (.inr (Finmap.mem_insert.mpr (.inr (ih _ m))))

theorem Log.card (a : Log f g w n) : g.keys.card = f.keys.card+n := by
  induction a with
  | empty => rfl
  | @push g w n b r i _ l free v ih =>
    have m : b ∈ g.keys := Finmap.mem_of_lookup_eq_some l
    rw [keys_insert_eq,keys_insert_eq,Finset.insert_eq_of_mem m,Finset.card_insert_of_notMem
      (fun m => free (Finmap.mem_keys.mp m)),ih,Nat.add_assoc]

private theorem back {b i : ℕ} {r : Row} {v : Word} (l : g.lookup b = some r)
    (fresh : i ∉ g) (dis : g.Disjoint h) (away : i ∉ h) (cur : s.reg 4 = .ptr i)
    (heap : s.heap = ((g.insert b (Function.update r 2 v)).insert i
      (directoryRow (.ptr b) (r 2) w)) ∪ h) :
    ∃ u, (pop.toRoutine 8).Runs s u 11 s.size ∧ u.heap = g ∪ h ∧
      u.reg 4 = w ∧ u.reg 8 = s.reg 8 ∧ u.reg 0 = s.reg 0 ∧ u.reg 9 = s.reg 9 := by
  have m : b ∈ g := Finmap.mem_of_lookup_eq_some l
  have ne : b ≠ i := fun e => fresh (e ▸ m)
  rw [← rows_insert_union away,← rows_insert_union (dis _ m)] at heap
  have old : (g ∪ h).lookup b = some r := (Finmap.lookup_union_left m).trans l
  have del : s.heap.erase i = (g ∪ h).insert b (Function.update r 2 v) := by
    rw [heap]
    apply Finmap.ext_lookup
    intro j
    by_cases e : j = i
    · subst j
      simp [ne.symm,Finmap.lookup_union_right fresh,Finmap.lookup_eq_none.mpr away]
    simp [e]
  have done : (s.heap.erase i).insert b (Function.update (Function.update r 2 v) 2 (r 2)) =
      g ∪ h := by
    rw [del,Function.update_idem,Function.update_eq_self]
    apply Finmap.ext_lookup
    intro j
    by_cases e : j = b
    · subst j;rw [Finmap.lookup_insert,old]
    simp [e]
  rw [Function.update_idem,Function.update_eq_self] at done
  have mem : i ∈ s.heap := by rw [heap];simp
  let u : Mem := ⟨((((s.put 1 (.ptr b)).put 2 (r 2)).put 3 w).put 4 w).reg,g ∪ h⟩
  have ev : pop.exec s = some u := by
    have rd : s.heap.lookup i = some (directoryRow (.ptr b) (r 2) w) := by
      rw [heap,Finmap.lookup_insert]
    have rb : (s.heap.erase i).lookup b = some (Function.update r 2 v) := by rw [del];simp
    simp +decide [pop,Step.seqList,Step.exec,Store.put,cur,rd,mem,rb,done,u,directoryRow]
  exact ⟨u,(Step.sound _ _ ev).1,rfl,by simp +decide [u,Store.put]⟩

theorem restore_runs (a : Log f g w n) (heap : s.heap = g ∪ h) (dis : g.Disjoint h)
    (cur : s.reg 4 = w) (nil : s.reg 8 = .nil) :
    ∃ t, restore.Runs s t (13*n+1) s.size ∧ t.heap = f ∪ h ∧
      t.reg 0 = s.reg 0 ∧ t.reg 9 = s.reg 9 := by
  induction a generalizing s with
  | empty => exact ⟨s,whileNeq_done (cur.trans nil.symm),heap,rfl,rfl⟩
  | @push g w n b r i _ l fresh v ih =>
    have ds : g.Disjoint h := fun _ m =>
      dis _ (Finmap.mem_insert.mpr (.inr (Finmap.mem_insert.mpr (.inr m))))
    obtain ⟨u,go,hu,ptr,z,x,y⟩ := back l fresh ds
      (dis _ (Finmap.mem_insert.mpr (.inl rfl))) cur heap
    obtain ⟨t,run,ht,r0,r9⟩ := ih hu ds ptr (z.trans nil)
    exact ⟨t,(whileNeq_step (g:=8) (by simp [cur,nil] : s.reg 4 ≠ s.reg 8) go run).mono
      (by omega) (by have := go.output_size;omega),ht,r0.trans x,r9.trans y⟩

end Marks

end DCH.Unified.Merger.PosState
