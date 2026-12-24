module
public import DCH.Unified.Merger.DisjointCoreCreate.CutTest
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreCreate
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore InitLane PerturbCmp CertRefine.PerturbBridge
open TieBookWrapper (Mem Heap Row Micro)
open MergerInit.Machine
open FingerTree24Mut (Step)
open scoped Classical

open SymbolicCreate
namespace Cuts

variable {s : Mem} {vs xs ys : List Loc} {v : Loc} {a : ℕ} {p : TaggedPoint}

theorem seek_runs (src : path s.heap (xs++v::ys)) (cur : s.reg 0 = first (xs++v::ys))
    (ptr : s.reg 5 = .ptr a) (row : TaggedPointRow s.heap a v.point)
    (nd : ((xs++v::ys).map Loc.point).Nodup) (nil : s.reg 4 = .nil) (live : s.reg 6 ≠ s.reg 4) :
    ∃ t, seek.Runs s t (26*(xs.length+1)+1) s.size ∧ Fixed s t ∧
      t.reg 0 = first ys ∧ t.reg 7 = .ptr v.cache ∧ path t.heap ys := by
  induction xs generalizing s with
  | nil =>
    obtain ⟨t,go,f,n,c,end_⟩ := test_runs (v:=v) (vs:=ys) src cur ptr row
    have stop : t.reg 6 = t.reg 4 := by rw [end_,ite_eq_left rfl,f.keep 4 (by decide) (by decide),nil]
    have done_ : seek.Runs t t 1 t.size := whileNeq_done stop
    exact ⟨_,(whileNeq_step live go done_).mono le_rfl (by simp [f.size]),
      f,n,c,by rw [f.heap];exact src.2.2⟩
  | cons q xs ih =>
    obtain ⟨t,go,f,n,_,more⟩ := test_runs (v:=q) (vs:=xs++v::ys) src cur ptr row
    rw [List.cons_append,List.map_cons,List.nodup_cons] at nd
    have ne : q.point ≠ v.point := fun e => nd.1 (e.symm ▸ List.mem_map_of_mem
      (f:=Loc.point) (List.mem_append_right xs List.mem_cons_self))
    have z := f.keep 4 (by decide) (by decide)
    obtain ⟨u,run,g,post⟩ := ih (s:=t) (by rw [f.heap];exact src.2.2) n
      ((f.keep 5 (by decide) (by decide)).trans ptr) (by rw [f.heap];exact row) nd.2
      (z.trans nil) (by rw [more,ite_eq_right ne,z];exact live)
    exact ⟨_,(whileNeq_step live go run).mono (by simp;omega) (by simp [f.size]),f.trans g,post⟩

theorem decompose {rest : List TaggedPoint}
    (sub : (p::rest).Sublist (vs.map Loc.point)) :
    ∃ xs v ys, vs = xs++v::ys ∧ v.point = p ∧ rest.Sublist (ys.map Loc.point) := by
  induction vs with
  | nil => simp at sub
  | cons q vs ih =>
    rw [List.map_cons] at sub
    by_cases e : q.point = p
    · subst p
      exact ⟨[],q,vs,rfl,rfl,List.cons_sublist_cons.mp sub⟩
    obtain ⟨xs,v,ys,eq,pt,su⟩ := ih (by cases sub with
      | cons _ h => exact h
      | cons_cons => contradiction)
    exact ⟨q::xs,v,ys,by rw [eq];rfl,pt,su⟩

def init (field : Fin 10) : Micro := .seq (.read 1 field 5) (.copy 5 6)
def find (field : Fin 10) : TieBookWrapper.Code := .seq 8 ((init field).toRoutine 8) seek

theorem find_runs {i : ℕ} {r : Row} {field : Fin 10} (ptr : s.reg 1 = .ptr i)
    (lk : s.heap.lookup i = some r) (end_ : r field = .ptr a)
    (src : path s.heap (xs++v::ys)) (cur : s.reg 0 = first (xs++v::ys))
    (row : TaggedPointRow s.heap a v.point) (nd : ((xs++v::ys).map Loc.point).Nodup)
    (nil : s.reg 4 = .nil) :
    ∃ t, (find field).Runs s t (26*(xs.length+1)+5) s.size ∧ t.heap = s.heap ∧
      (∀ j : Fin 16, 1 ≤ j.val → j.val ≤ 4 → t.reg j = s.reg j) ∧
      t.reg 0 = first ys ∧ t.reg 7 = .ptr v.cache ∧ path t.heap ys := by
  let w := (s.put 5 (.ptr a)).put 6 (.ptr a)
  have ev : (init field).exec s = some w := by
    simp +decide [init,Step.exec,w,Store.put,ptr,lk,end_]
  obtain ⟨t,go,f,rest⟩ := seek_runs (s:=w) src (by simp +decide [w,Store.put,cur])
    (by simp +decide [w,Store.put]) row nd (by simp +decide [w,Store.put,nil])
    (by simp +decide [w,Store.put,nil])
  refine ⟨_,(Routine.seq_runs 8 (Step.sound _ _ ev).1 go).mono
    (by change 3+1+_ ≤ _;omega) (max_le le_rfl le_rfl),f.heap,?_,rest⟩
  intro j l h
  rw [f.keep j l (by omega)]
  fin_cases j <;> first | rfl | contradiction

end Cuts
end DCH.Unified.Merger.DisjointCoreCreate
