module

public import DCH.Unified.Merger.PhysMergerImpl.Rows
public import DCH.Unified.Merger.MergerReplace.Paint
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerImpl
open PointerMachine HeapFrame DCH.Merger DCH.Merger.Physical DCH.Unified.JoinDelete
open DCH.JoinDelete.Physical (Directory)
open MergerReplace CertRefine PerturbCmp Filter
open FingerTree24Mut (Step)
open scoped Classical

namespace Bypass
open MergerReplace.Search (atAddr node model front back first_eq last_eq bypass)
open PointerBridgeSearch

open SymbolicCreate (PtCells)

/-- Reuse the projected cells. Read the next link before replacing the
tagged-point pointer with coordinates and installing both boundary jumps. -/
def paint : Step 16 10 := .seqList [
  .read 0 1 5,.read 0 2 6,.read 5 0 7,.write 0 0 7,.read 5 1 7,.write 0 1 7,
  .read 5 2 7,.write 0 2 7,.write 0 3 1,.write 0 4 6,
  .ifEq 6 8 (.write 0 5 3) (.write 0 5 8),.ifEq 1 8 (.write 0 6 4) (.write 0 6 8),
  .write 0 7 8,.write 0 8 8,.write 0 9 8,.copy 0 1,.copy 6 0]

def loop : CertRefine.Program := repeatWhileNeq 0 8 8 (paint.toRoutine 8)

variable {h f : Rows 10} {s : Mem} {xs : List TaggedPoint}
    {ads : List ℕ} {i : ℕ} {p : TaggedPoint}

theorem step_runs (heap : s.heap = h ∪ f) (dis : h.Disjoint f)
    (pts : PtCells f h (p::xs) (i::ads)) (cur : s.reg 0 = .ptr i)
    (nil : s.reg 8 = .nil) :
    ∃ t v, (paint.toRoutine 8).Runs s t 35 s.size ∧
      t.heap = h.insert i (row v p (s.reg 1) (front ads) (s.reg 3) (s.reg 4)) ∪ f ∧
      t.reg 0 = front ads ∧ t.reg 1 = .ptr i ∧
      t.reg 3 = s.reg 3 ∧ t.reg 4 = s.reg 4 ∧ t.reg 8 = .nil := by
  obtain ⟨⟨r,j,lk,_,pt,next,v,rd,x,y,z⟩,_⟩ := pts
  have l : s.heap.lookup i = some r := by
    rw [heap,Finmap.lookup_union_left (Finmap.mem_of_lookup_eq_some lk),lk]
  have read : s.heap.lookup j = some v := heap ▸ under dis rd
  let u : Mem := ⟨(((((((s.put 5 (.ptr j)).put 6 (front ads)).put 7 (.scalar p.pt.1)).put
    7 (.scalar p.pt.2)).put 7 (.scalar p.tag.code)).put 1 (.ptr i)).put 0 (front ads)).reg,
    s.heap.insert i (row r p (s.reg 1) (front ads) (s.reg 3) (s.reg 4))⟩
  have a : j ≠ i := fun e => dis i (Finmap.mem_of_lookup_eq_some lk)
    (e ▸ Finmap.mem_of_lookup_eq_some rd)
  change r 2 = front ads at next
  have ev : paint.exec s = some u := by
    simp +decide [paint,Step.seqList,Step.exec,u,Store.put,cur,l,pt,next,read,x,y,z,
      Finmap.lookup_insert_of_ne _ a,nil,row]
    split_ifs <;> simp +decide [*]
  have go : (paint.toRoutine 8).Runs s u 35 s.size := (Step.sound _ _ ev).1
  refine ⟨u,r,go,?_,?_⟩
  · change s.heap.insert i _ = _
    rw [heap,Finmap.insert_union]
  simp +decide [Store.put,u,nil]

theorem loop_runs (heap : s.heap = h ∪ f) (dis : h.Disjoint f)
    (pts : PtCells f h xs ads) (nd : ads.Nodup) (cur : s.reg 0 = front ads)
    (nil : s.reg 8 = .nil) :
    ∃ t g, loop.Runs s t (37*ads.length+1) s.size ∧ t.heap = g ∪ f ∧ g.Disjoint f ∧
      g.keys = h.keys ∧ Path g (s.reg 3) (s.reg 4) (s.reg 1) xs ads ∧
      t.reg 3 = s.reg 3 ∧ t.reg 4 = s.reg 4 ∧
      ∀ j, j ∉ ads → g.lookup j = h.lookup j := by
  induction xs generalizing ads h s with
  | nil =>
    cases ads with
    | cons => contradiction
    | nil => exact ⟨s,h,whileNeq_done (cur.trans nil.symm),heap,dis,rfl,trivial,rfl,rfl,fun _ _ => rfl⟩
  | cons p ps ih =>
    cases ads with
    | nil => contradiction
    | cons i is =>
      change s.reg 0 = .ptr i at cur
      obtain ⟨u,v,go,hu,next,prev,left,right,null⟩ :=
        step_runs heap dis pts cur nil
      obtain ⟨⟨_,_,lk,_⟩,tail⟩ := pts
      have m := Finmap.mem_of_lookup_eq_some lk
      obtain ⟨new,uniq⟩ := List.nodup_cons.mp nd
      obtain ⟨t,g,run,out,sep,keys,path,l,r,keep⟩ := ih hu
        (rows_disjoint_insert_left dis (dis _ m)) (Search.tail_cells tail new) uniq next null
      have ne : s.reg 0 ≠ s.reg 8 := by simp [cur,nil]
      have le := go.output_size
      rw [left,right,prev] at path
      refine ⟨t,g,(whileNeq_step ne go run).mono (by rw [List.length_cons];omega) (by omega),
        out,sep,?_,⟨⟨v,(keep i new).trans (Finmap.lookup_insert _)⟩,path⟩,
        l.trans left,r.trans right,?_⟩
      · rw [keys,keys_insert_eq,Finset.insert_eq_of_mem (Finmap.mem_keys.mpr m)]
      intro j hj
      rw [List.mem_cons,not_or] at hj
      rw [keep j hj.2,Finmap.lookup_insert_of_ne _ hj.1]


end Bypass

end DCH.Unified.Merger.PhysMergerImpl
