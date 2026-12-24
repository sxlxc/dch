module

public import DCH.Unified.Merger.MergerReplace.SearchRows
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.MergerReplace
open PointerMachine HeapFrame DCH.Merger DCH.Merger.Physical DCH.Unified.JoinDelete
open DCH.JoinDelete.Physical (Directory)
open CertRefine PerturbCmp Filter
open FingerTree24Mut (Step Item)
open Splitter (physSplitter firstPtr lastPtr OpenShape)
open scoped Classical

namespace Search
open SymbolicCreate (PtCells)

/-- Cursor, predecessor and ordinal are in registers zero through two.
Registers three and four hold the two ends of the bypass. -/
def paint : Step 16 10 := .seqList [
  .read 0 1 5,.read 0 2 6,.read 5 0 7,.write 0 0 7,.read 5 1 7,.write 0 1 7,
  .read 5 2 7,.write 0 2 7,.write 0 3 1,.write 0 4 6,.write 0 5 2,
  .ifEq 6 8 (.write 0 6 3) (.write 0 6 8),.ifEq 1 8 (.write 0 7 4) (.write 0 7 8),
  .write 0 8 8,.write 0 9 8,.copy 0 1,.copy 6 0]

def inc : CertRefine.Program := Assignment.routine (.arithmetic .add 2 9 2) 10
def step : CertRefine.Program := .seq 8 (paint.toRoutine 8) inc
def loop : CertRefine.Program := repeatWhileNeq 0 8 8 step

variable {h f : Rows 10} {s : Mem} {xs : List TaggedPoint}
    {ads : List ℕ} {i n : ℕ} {p : TaggedPoint}

theorem step_runs (heap : s.heap = h ∪ f) (dis : h.Disjoint f)
    (pts : PtCells f h (p::xs) (i::ads)) (cur : s.reg 0 = .ptr i)
    (num : s.reg 2 = .scalar n) (nil : s.reg 8 = .nil) (one : s.reg 9 = .scalar 1) :
    ∃ t v, step.Runs s t 37 s.size ∧
      t.heap = h.insert i (row v p (s.reg 1) (front ads) (s.reg 3) (s.reg 4) n) ∪ f ∧
      t.reg 0 = front ads ∧ t.reg 1 = .ptr i ∧ t.reg 2 = .scalar ↑(n+1) ∧
      t.reg 3 = s.reg 3 ∧ t.reg 4 = s.reg 4 ∧ t.reg 8 = .nil ∧ t.reg 9 = .scalar 1 := by
  obtain ⟨⟨r,j,lk,_,pt,next,v,rd,x,y,z⟩,_⟩ := pts
  have l : s.heap.lookup i = some r := by
    rw [heap,Finmap.lookup_union_left (Finmap.mem_of_lookup_eq_some lk),lk]
  have read : s.heap.lookup j = some v := heap ▸ under dis rd
  let u : Mem := ⟨(((((((s.put 5 (.ptr j)).put 6 (front ads)).put 7 (.scalar p.pt.1)).put
    7 (.scalar p.pt.2)).put 7 (.scalar p.tag.code)).put 1 (.ptr i)).put 0 (front ads)).reg,
    s.heap.insert i (row r p (s.reg 1) (front ads) (s.reg 3) (s.reg 4) n)⟩
  have a : j ≠ i := fun e => dis i (Finmap.mem_of_lookup_eq_some lk)
    (e ▸ Finmap.mem_of_lookup_eq_some rd)
  change r 2 = front ads at next
  have ev : paint.exec s = some u := by
    simp +decide [paint,Step.seqList,Step.exec,u,Store.put,cur,l,pt,next,read,x,y,z,
      Finmap.lookup_insert_of_ne _ a,nil,num,row]
    split_ifs <;> simp +decide [*]
  have go : (paint.toRoutine 8).Runs s u 35 s.size := (Step.sound _ _ ev).1
  have run : inc.Runs u (u.put 2 (.scalar ↑(n+1))) 1 u.size := by
    apply Assignment.runs
    simp +decide [Assignment.eval,u,Store.put,num,one,Arithmetic.eval]
  refine ⟨_,r,(Routine.seq_runs 8 go run).mono le_rfl (max_le le_rfl go.output_size),?_,?_⟩
  · change s.heap.insert i _ = _
    rw [heap,Finmap.insert_union]
  simp +decide [Store.put,u,nil,one]

theorem tail_cells {r : Row} (pts : PtCells f h xs ads) (fresh : i ∉ ads) :
    PtCells f (h.insert i r) xs ads := by
  induction xs generalizing ads with
  | nil => cases ads <;> exact pts
  | cons p xs ih =>
    cases ads with
    | nil => contradiction
    | cons j js =>
      obtain ⟨⟨v,k,l,rest⟩,tail⟩ := pts
      rw [List.mem_cons,not_or] at fresh
      exact ⟨⟨v,k,(Finmap.lookup_insert_of_ne _ (Ne.symm fresh.1)).trans l,rest⟩,ih tail fresh.2⟩

theorem loop_runs (heap : s.heap = h ∪ f) (dis : h.Disjoint f)
    (pts : PtCells f h xs ads) (nd : ads.Nodup) (cur : s.reg 0 = front ads)
    (num : s.reg 2 = .scalar n) (nil : s.reg 8 = .nil) (one : s.reg 9 = .scalar 1) :
    ∃ t g, loop.Runs s t (39*ads.length+1) s.size ∧ t.heap = g ∪ f ∧ g.Disjoint f ∧
      g.keys = h.keys ∧ Path g (s.reg 3) (s.reg 4) (s.reg 1) n xs ads ∧
      t.reg 3 = s.reg 3 ∧ t.reg 4 = s.reg 4 ∧
      ∀ j, j ∉ ads → g.lookup j = h.lookup j := by
  induction xs generalizing ads h s n with
  | nil =>
    cases ads with
    | cons => contradiction
    | nil => exact ⟨s,h,whileNeq_done (cur.trans nil.symm),heap,dis,rfl,trivial,rfl,rfl,fun _ _ => rfl⟩
  | cons p ps ih =>
    cases ads with
    | nil => contradiction
    | cons i is =>
      change s.reg 0 = .ptr i at cur
      obtain ⟨u,v,go,hu,next,prev,index,left,right,null,unit⟩ :=
        step_runs heap dis pts cur num nil one
      obtain ⟨⟨_,_,lk,_⟩,tail⟩ := pts
      have m := Finmap.mem_of_lookup_eq_some lk
      obtain ⟨new,uniq⟩ := List.nodup_cons.mp nd
      obtain ⟨t,g,run,out,sep,keys,path,l,r,keep⟩ := ih hu
        (rows_disjoint_insert_left dis (dis _ m)) (tail_cells tail new) uniq next index null unit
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

end Search

end DCH.Unified.Merger.MergerReplace
