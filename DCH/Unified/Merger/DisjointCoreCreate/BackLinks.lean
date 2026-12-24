module
public import DCH.Unified.Merger.DisjointCoreCreate.Scan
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

def doubly (h : Heap) (xs : List Loc) := wire 8 (wire 9 h xs) xs.reverse

namespace BackLinks

variable {s : Mem} {h : Heap} {xs ys : List Loc}

theorem spine (ok : ∀ v ∈ xs, Ready h v) (nd : (ids xs).Nodup) :
    Spine 9 (wire 9 h xs) (first xs) (ids xs) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨n,d⟩ := List.nodup_cons.mp nd
    obtain ⟨r,lk,_⟩ := (ok _ List.mem_cons_self).row
    refine ⟨rfl,_,top_read lk n,?_⟩
    change Spine 9 _ (first xs) _
    apply (ih (fun _ m => ok _ (.tail _ m)) d).mono
    intro i m
    rw [wire_cons lk n,Finmap.lookup_insert_of_ne _ (fun (e : i = x.addr) => n (e ▸ m))]

def link : Micro := .seqList [.write 0 8 2,.copy 0 2,.read 0 9 0]
def run := loop 0 8 (lift (link.toRoutine 8))
def program := seq (lift (rCopy 1 0)) run

theorem run_aux (path : Spine 9 h (s.reg 0) (ids xs)) (heap : s.heap = wire 8 h ys)
    (nd : (ids (xs.reverse ++ ys)).Nodup) (last : s.reg 2 = first ys) (nil : s.reg 8 = .nil) :
    ∃ t, Run run s t (7*xs.length+1) s.size ∧ t.heap = wire 8 h (xs.reverse ++ ys) ∧
      t.reg 1 = s.reg 1 := by
  induction xs generalizing s ys with
  | nil =>
    have z : s.reg 0 = .nil := path
    exact ⟨s,MergerInit.Machine.done (z.trans nil.symm),heap,rfl⟩
  | cons x xs ih =>
    rw [List.reverse_cons,List.append_assoc,List.singleton_append] at nd ⊢
    have fr : x.addr ∉ ids ys := by
      rw [ids,List.map_append] at nd
      have right := (List.nodup_append.mp nd).2.1
      exact (List.nodup_cons.mp right).1
    obtain ⟨cur,r,lk,tail⟩ := path
    let u : Mem := ⟨((s.put 2 (.ptr x.addr)).put 0 (r 9)).reg,wire 8 h (x::ys)⟩
    have rd : s.heap.lookup x.addr = some r := by rw [heap,outside fr,lk]
    have ev : link.exec s = some u := by
      simp +decide [link,Step.seqList,Step.exec,Store.put,u,cur,last,rd,wire_cons lk fr,← heap]
    have go : Run (lift (link.toRoutine 8)) s u 5 s.size := bank (Step.sound _ _ ev).1
    obtain ⟨t,rest,out,save⟩ := ih (s:=u) (by simpa [u,Store.put] using tail) rfl nd
      (by simp +decide [u,Store.put];rfl) (by simp +decide [u,Store.put,nil])
    have sz : u.size = s.size := by simp [u,Store.size,heap]
    exact ⟨t,(more (by simp [cur,nil]) go rest).mono (by rw [List.length_cons];omega)
      (by omega),out,by simpa +decide [u,Store.put] using save⟩

theorem program_runs (a : Sweep.At s h [] xs) (ok : Sweep.Valid h [] xs) :
    ∃ t, Run program s t (7*xs.length+3) s.size ∧ t.heap = doubly h xs ∧ t.reg 1 = first xs := by
  let u := s.put 0 (s.reg 1)
  have path : Spine 9 (wire 9 h xs) (u.reg 0) (ids xs) := by
    rw [show u.reg 0 = first xs by simp [u,Store.put,a.stack]]
    exact spine ok.ready ok.nd
  obtain ⟨t,run',out,save⟩ := run_aux (ys:=[]) path a.heap
    (by simpa [ids] using ok.parts.2.1) (by simp +decide [u,Store.put,a.input])
    (by simp +decide [u,Store.put,a.nil])
  rw [List.append_nil] at out
  exact ⟨_,((bank (rCopy_runs s 1 0)).then run').mono (by omega) (max_le le_rfl le_rfl),
    out,by simpa +decide [u,Store.put,a.stack] using save⟩

end BackLinks

end DCH.Unified.Merger.DisjointCoreCreate
