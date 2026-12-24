module

public import DCH.Unified.Merger.DirectLinks.Adopt
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DirectLinks
open PointerMachine HeapFrame DCH.Merger DCH.Merger.Physical DCH.Unified.JoinDelete
open DCH.JoinDelete.Physical (Directory)
open MergerReplace CertRefine PerturbCmp PhysMergerImpl
open FingerTree24Mut (Step)
open scoped Classical

namespace Neighbor
open Repair

/-- Only the immediate opposite predecessor and successor are candidates.
A shared base address triggers two reciprocal hardware writes. -/
def probe (j : Fin regs) : Step regs 10 := .ifEq j 8 .skip (.seqList [
  .read 33 0 37,.read j 0 38,.ifEq 37 38 (.seq (.write 33 4 j) (.write j 4 33)) .skip])

def join (h : Rows 10) (i : ℕ) (w : Word) : Rows 10 :=
  match w with
  | .ptr j =>
    if fieldAt h i 0 = fieldAt h j 0 then
      (h.insert i (Function.update (fieldAt h i) 4 (.ptr j))).insert j
        (Function.update (fieldAt h j) 4 (.ptr i))
    else h
  | _ => h

variable {s : State} {i : ℕ} {w : Word} {A : Finset ℕ} {h g : Rows 10}

theorem linked {j : ℕ} (same : fieldAt h i 0 = fieldAt h j 0) :
    fieldAt (join h i (.ptr j)) i 4 = .ptr j ∧ fieldAt (join h i (.ptr j)) j 4 = .ptr i := by
  simp only [join,same,↓reduceIte]
  by_cases e : i = j
  · subst j;simp [fieldAt]
  simp [fieldAt,e]

def Stay (s t : State) := ∀ i : Fin regs, i ≠ 37 → i ≠ 38 → t.reg i = s.reg i

theorem probe_runs {port : Fin regs} (cur : s.reg 33 = .ptr i) (nil : s.reg 8 = .nil)
    (other : s.reg port = w) (hi : port = 30 ∨ port = 36)
    (mi : i ∈ A) (tar : Target A w) (sub : A ⊆ s.heap.keys) :
    ∃ t, ((probe port).toRoutine 8).Runs s t 10 s.size ∧ Stay s t ∧
      t.heap = join s.heap i w ∧ Preserves s.heap t.heap A := by
  rcases tar with rfl|⟨j,mj,rfl⟩
  · have ev : (probe port).exec s = some s := by simp [probe,Step.exec,other,nil]
    refine ⟨s,(Step.sound _ _ ev).1.mono ?_ le_rfl,fun _ _ _ => rfl,rfl,.refl ..⟩
    rcases hi with rfl|rfl <;> decide
  obtain ⟨r,lk⟩ := Finmap.mem_iff.mp (Finmap.mem_keys.mp (sub mi))
  obtain ⟨v,rd⟩ := Finmap.mem_iff.mp (Finmap.mem_keys.mp (sub mj))
  let t : State := ⟨((s.put 37 (r 0)).put 38 (v 0)).reg,join s.heap i (.ptr j)⟩
  have first : fieldAt s.heap i = r := funext (at_read lk)
  have second : fieldAt s.heap j = v := funext (at_read rd)
  have ev : (probe port).exec s = some t := by
    by_cases e : j = i
    · subst j
      obtain rfl := Option.some.inj (lk.symm.trans rd)
      rcases hi with rfl|rfl <;>
        simp +decide [probe,Step.seqList,Step.exec,cur,other,nil,lk,Store.put,t,join,first]
    rcases hi with rfl|rfl <;> by_cases eq : r 0 = v 0 <;>
      simp +decide [probe,Step.seqList,Step.exec,cur,other,nil,lk,rd,Store.put,t,join,first,second,e,eq]
  refine ⟨t,(Step.sound _ _ ev).1.mono ?_ le_rfl,?_,rfl,?_⟩
  · rcases hi with rfl|rfl <;> decide
  · intro a b c;simp [t,Store.put,b,c]
  change Preserves _ (join s.heap i (.ptr j)) _
  simp only [join,first,second]
  split
  · have x := overwrite (v:=Function.update r 4 (.ptr j)) mi lk (fun _ m =>
      Function.update_of_ne (by omega) ..)
    by_cases e : j = i
    · subst j
      obtain rfl := Option.some.inj (lk.symm.trans rd)
      simpa using x
    exact x.trans (overwrite mj ((Finmap.lookup_insert_of_ne _ e).trans rd)
      (fun _ m => Function.update_of_ne (by omega) ..))
  exact .refl ..

end Neighbor

end DCH.Unified.Merger.DirectLinks
