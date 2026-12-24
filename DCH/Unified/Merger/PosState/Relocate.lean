module

public import DCH.Unified.Merger.PosState.Header
public import DCH.Unified.Merger.SmallSideMerger.Convert
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PosState
open PointerMachine HeapFrame DCH.Merger DCH.Merger.Physical DCH.Unified.JoinDelete
open DCH.JoinDelete.Physical (Directory)
open MergerReplace CertRefine DirectLinks
open FingerTree24Mut (Step)
open scoped Classical

namespace Relocate

def fields : List (Fin 10) := [0,1,2,3,4,5,6,7,8,9]

def copy : List (Fin 10) → CertRefine.Program
  | [] => .skip 16 10
  | i::is => .seq 8 ((Step.seq (.read 9 i 2) (.write 15 i 2)).toRoutine 8) (copy is)

def pop : Step 16 10 := .seq (.free 9) (.copy 15 9)
def move : CertRefine.Program := .seq 8 (copy fields) (pop.toRoutine 8)

variable {s : Mem} {old dir : ℕ} {h : Rows 10} {r v : Row}

theorem copy_runs (heap : s.heap = (h.insert dir v).insert old r)
    (ne : dir ≠ old) (src : s.reg 9 = .ptr old) (dst : s.reg 15 = .ptr dir)
    (is : List (Fin 10)) :
    ∃ t w, (copy is).Runs s t (4*is.length) s.size ∧
      t.heap = (h.insert dir w).insert old r ∧ t.reg 9 = .ptr old ∧
      t.reg 15 = .ptr dir ∧ t.reg 0 = s.reg 0 ∧
      ∀ j, w j = if j ∈ is then r j else v j := by
  induction is generalizing s v with
  | nil => exact ⟨s,v,Routine.skip_runs _,heap,src,dst,rfl,by simp⟩
  | cons i is ih =>
    let w := Function.update v i (r i)
    let u : Mem := ⟨(s.put 2 (r i)).reg,(h.insert dir w).insert old r⟩
    have ev : (Step.seq (.read 9 i 2) (.write 15 i 2)).exec s = some u := by
      simp +decide [Step.exec,Store.put,u,src,dst,heap,ne,w]
      apply Finmap.ext_lookup
      intro j
      by_cases e : j = old
      · subst j; simp [ne.symm]
      by_cases k : j = dir
      · subst j; simp [ne]
      simp [e,k]
    have step : ((Step.seq (.read 9 i 2) (.write 15 i 2)).toRoutine 8).Runs s u 3 s.size :=
      (Step.sound _ _ ev).1
    obtain ⟨t,z,go,ht,top,save,keep,eq⟩ := ih (s:=u) (v:=w) rfl
      (by simp +decide [u,Store.put,src]) (by simp +decide [u,Store.put,dst])
    refine ⟨t,z,(Routine.seq_runs 8 step go).mono (by rw [List.length_cons];omega)
      (max_le le_rfl step.output_size),ht,top,save,by simp +decide [keep,u,Store.put],?_⟩
    intro j
    rw [eq]
    by_cases e : j = i <;> simp [w,e]

theorem move_runs (heap : s.heap = (h.insert dir v).insert old r)
    (free : old ∉ h) (ne : dir ≠ old) (src : s.reg 9 = .ptr old) (dst : s.reg 15 = .ptr dir) :
    ∃ t, move.Runs s t 44 s.size ∧ t.heap = h.insert dir r ∧
      t.reg 9 = .ptr dir ∧ t.reg 0 = s.reg 0 := by
  obtain ⟨u,w,go,hu,p,q,keep,eq⟩ := copy_runs heap ne src dst fields
  have all : w = r := by
    funext j
    rw [eq,ite_eq_left (show j ∈ fields by fin_cases j <;> decide)]
  subst w
  let t : Mem := ⟨(u.put 9 (.ptr dir)).reg,h.insert dir r⟩
  have del : u.heap.erase old = h.insert dir r := by
    rw [hu,erase_new (by simp [free,ne.symm])]
  have live : old ∈ u.heap := by rw [hu];simp
  have ev : pop.exec u = some t := by simp +decide [pop,Step.exec,p,q,del,live,t,Store.put]
  have run : (pop.toRoutine 8).Runs u t 3 u.size := (Step.sound _ _ ev).1
  exact ⟨t,(Routine.seq_runs 8 go run).mono (by decide) (max_le le_rfl go.output_size),
    rfl,rfl,by simp +decide [t,Store.put,keep]⟩

end Relocate

end DCH.Unified.Merger.PosState
