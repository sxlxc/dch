module
public import DCH.Unified.Merger.DisjointCoreCreate.MergeChoose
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

namespace Merge

def run := loop 3 8 step

variable {s : Mem} {h : Heap} {xs ys zs : List Loc}

theorem run_aux (ms : List Loc) (eq : mix xs ys = ms)
    (a : At s h xs ys zs) (l : Stream h xs) (r : Stream h ys)
    (ok : ∀ v ∈ zs, Ready h v) (nd : (ids (ms.reverse ++ zs)).Nodup) :
    ∃ t, Run run s t ((rate+2)*ms.length+1) s.size ∧ At t h [] [] (ms.reverse ++ zs) := by
  induction ms generalizing s xs ys zs with
  | nil =>
    have len := (show (mix xs ys).Perm (xs ++ ys) from List.merge_perm_append _).length_eq
    rw [eq] at len
    obtain ⟨rfl,rfl⟩ := List.append_eq_nil_iff.mp (List.length_eq_zero_iff.mp len.symm)
    have z : s.reg 3 = s.reg 8 := a.flag.trans a.nil.symm
    exact ⟨s,by simpa [run] using MergerInit.Machine.done (p:=step) z,a⟩
  | cons m ms ih =>
    have nz : mix xs ys ≠ [] := by rw [eq];simp
    have sep : ∀ v ∈ mix xs ys, v.addr ∉ ids zs := by
      rw [eq]
      rw [ids,List.map_append,List.nodup_append] at nd
      exact fun v mv hm => nd.2.2 _ (List.mem_map.mpr
        ⟨v,List.mem_reverse.mpr mv,rfl⟩) _ hm rfl
    obtain ⟨u,x,us,vs,one,split,ul,ur,mid,hx⟩ := choose a l r ok nz sep
    obtain ⟨rfl,tail⟩ := List.cons.inj (split.symm.trans eq)
    rw [List.reverse_cons,List.append_assoc,List.singleton_append] at nd ⊢
    have moreReady : ∀ v ∈ x::zs, Ready h v := by
      intro v mv
      rcases List.mem_cons.mp mv with rfl|mem
      · exact hx
      exact ok v mem
    obtain ⟨t,two,out⟩ := ih tail mid ul ur moreReady nd
    have ne : s.reg 3 ≠ s.reg 8 := by
      have n : xs ++ ys ≠ [] := by
        intro e
        obtain ⟨rfl,rfl⟩ := List.append_eq_nil_iff.mp e
        simp [mix] at nz
      rw [a.flag,a.nil]
      generalize xs ++ ys = ws at n ⊢
      cases ws <;> first | contradiction | simp [first,front,optPtr]
    have sz : u.size = s.size := by simp [Store.size,mid.heap,a.heap]
    exact ⟨t,(more ne one two).mono (by rw [List.length_cons,Nat.mul_succ];omega)
      (by omega),out⟩

def start : Micro := .seqList [.clear 8,.clear 2,.const 1 7,.ifEq 0 8 (.copy 1 3) (.copy 0 3)]
def program := seq (lift (start.toRoutine 8)) run

theorem program_runs (l : Stream s.heap xs) (r : Stream s.heap ys)
    (nd : (ids (xs ++ ys)).Nodup) (a : s.reg 0 = first xs) (b : s.reg 1 = first ys) :
    ∃ t, Run program s t ((rate+2)*(xs.length+ys.length)+10) s.size ∧
      At t s.heap [] [] (mix xs ys).reverse := by
  let u := (((s.put 8 .nil).put 2 .nil).put 7 (value .gt)).put 3 (first (xs++ys))
  have ev : start.exec s = some u := by
    cases xs <;> simp +decide [start,Step.exec,Step.seqList,u,Store.put,a,b,first,front,
      optPtr,value,DCH.Perturb.Sparse.Physical.encode]
  have init : At u s.heap xs ys [] := by
    constructor <;> first | rfl | simp +decide [u,Store.put,a,b,first,front,optPtr]
  have perm : (mix xs ys).Perm (xs++ys) := List.merge_perm_append _
  have uniq : (ids ((mix xs ys).reverse ++ [])).Nodup := by
    rw [List.append_nil,ids,List.map_reverse,List.nodup_reverse]
    exact (perm.map Loc.addr).nodup_iff.mpr nd
  obtain ⟨t,go,out⟩ := run_aux _ rfl init l r (by simp) uniq
  have one : Run (lift (start.toRoutine 8)) s u 8 s.size := bank (Step.sound _ _ ev).1
  rw [List.append_nil] at out
  exact ⟨t,(one.then go).mono (by rw [perm.length_eq,List.length_append];omega) (max_le le_rfl le_rfl),out⟩

end Merge

end DCH.Unified.Merger.DisjointCoreCreate
