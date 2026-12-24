module

public import DCH.Unified.Merger.MergerReplace.Pop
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

namespace Dispose

def loop : Code := repeatWhileNeq 10 11 8 step
def start : Step regs 10 := .seqList [.copy 9 10,.read 10 0 9,.clear 11]

private theorem bill (c x y b k : ℕ)
    (ih : k + (c+16)*b ≤ (c+16)*y + 1) :
    c*(1+x)+13+2+k+(c+16)*b ≤ (c+16)*(x+y+1)+1 := by
  simp only [Nat.add_mul,Nat.mul_add,Nat.mul_one] at ih ⊢
  omega

theorem loop_runs {base h frame : Rows 10} {band p : ℕ} {w : Word} {zs : List Segment}
    {s : State} (a : Forest base band w zs p h)
    (heap : s.heap = h ∪ frame) (sep : h.Disjoint frame)
    (ptr : s.reg 10 = w) (nil : s.reg 11 = .nil) :
    ∃ t k, loop.Runs s t k s.size ∧ t.heap = base ∪ frame ∧
      base.Disjoint frame ∧ t.reg 9 = s.reg 9 ∧
      k + (physSplitter.C+16)*base.keys.card ≤ (physSplitter.C+16)*h.keys.card + 1 := by
  induction a generalizing s with
  | nil =>
    exact ⟨s,1,whileNeq_done (ptr.trans nil.symm),heap,sep,rfl,by omega⟩
  | @cons i next z zs row p q tree rest one tail dis fresh ih =>
    have nf : i ∉ frame := sep _ (Finmap.mem_insert.mpr (.inl rfl))
    have both : (tree ∪ rest).Disjoint frame := fun j m => sep j (Finmap.mem_insert.mpr (.inr m))
    obtain ⟨df,rf⟩ := rows_disjoint_union_left.mp both
    have eq : s.heap = (tree ∪ (rest ∪ frame)).insert i row := by
      rw [heap,← rows_insert_union nf,rows_union_assoc]
    have absent : i ∉ tree ∪ (rest ∪ frame) := by
      rw [← rows_union_assoc,Finmap.mem_union,not_or];exact ⟨fresh,nf⟩
    obtain ⟨u,go,hu,cur,null,keep⟩ := step_runs one eq
      (rows_disjoint_union_right.mpr ⟨dis,df⟩) absent ptr nil
    obtain ⟨t,k,run,out,d,save,cost⟩ := ih hu rf cur null
    have ne : s.reg 10 ≠ s.reg 11 := by simp [ptr,nil]
    have sz := go.output_size
    refine ⟨t,_,(whileNeq_step ne go run).mono le_rfl (by omega),out,d,save.trans keep,?_⟩
    rw [keys_insert_card_of_notMem _ (fun m => fresh (Finmap.mem_keys.mp m)),rows_union_card dis]
    exact bill _ _ _ _ _ cost

theorem first {base h : Rows 10} {band dir p : ℕ} {zs : List Segment}
    (a : Forest base band (.ptr dir) zs p h) :
    ∃ row, h.lookup dir = some row ∧ row 0 = .ptr band := by
  cases a with
  | cons one => exact ⟨_,Finmap.lookup_insert _,(Handle.next_eq one).2⟩

private theorem cost (c n m k w rate : ℕ) (hc : 1000 ≤ c) (hr : c+1024 ≤ rate)
    (h : k+(c+16)*m ≤ (c+16)*n+1) (l : w ≤ 64*(1+m)) :
    5+1+(k+1+w) ≤ rate*(1+n) := by
  have x := Nat.mul_le_mul_right m (show 64 ≤ c+16 by omega)
  have y := Nat.mul_le_mul_right n (show c+16 ≤ rate by omega)
  rw [Nat.mul_add,Nat.mul_one];omega

end Dispose

open Dispose MergerBands

def reclaimIndexRoutine : Code :=
  .seq 8 (start.toRoutine 8) (.seq 8 loop (reclaimBandsRoutine.bank 64))

theorem reclaimIndexRoutine_runs (d : Directory) (dir : ℕ) (I : Inputs) (loc : LocatorTable)
    (phi : ℕ) (s : State) (owned frame : Rows 10)
    (rep : IndexRep d dir I loc phi owned)
    (heap : s.heap = owned ∪ frame) (sep : owned.Disjoint frame)
    (ptr : s.reg 9 = .ptr dir) :
    ∃ t work, reclaimIndexRoutine.Runs s t work s.size ∧ t.heap = frame ∧
      work ≤ treeCap * (1 + owned.keys.card) := by
  obtain ⟨band,base,zs,p,sel,b,a,_⟩ := rep.parts
  obtain ⟨row,l,hd⟩ := first a
  have lk : s.heap.lookup dir = some row := by
    rw [heap,Finmap.lookup_union_left (Finmap.mem_of_lookup_eq_some l),l]
  let u := ((s.put 10 (.ptr dir)).put 9 (.ptr band)).put 11 .nil
  have init : (start.toRoutine 8).Runs s u 5 s.size :=
    (Step.sound _ _ (by simp +decide [start,Step.exec,Step.seqList,u,Store.put,ptr,lk,hd])).1
  obtain ⟨v,k,run,hv,df,save,paid⟩ := loop_runs (s:=u) a heap sep
    (by simp +decide [u,Store.put]) (by simp [u,Store.put])
  have root : v.reg 9 = .ptr band := by simp +decide [save,u,Store.put]
  obtain ⟨t,w,go,out,bound⟩ := reclaimBandsRoutine_runs
    (v.base (R:=16) (K:=64)) b.layout hv df root
  have endRun := reclaimBandsRoutine.bank_runs (v.extra (R:=16) (K:=64)) go
  rw [Store.extend_base] at endRun
  exact ⟨_,_,(Routine.seq_runs 8 init (Routine.seq_runs 8 run endRun)).mono le_rfl
    (max_le le_rfl (max_le le_rfl run.output_size)),out,
    Dispose.cost _ _ _ _ _ _ Splitter.Full.cap_min treeCap_min paid bound⟩

end DCH.Unified.Merger.MergerReplace
