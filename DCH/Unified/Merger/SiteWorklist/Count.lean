module

public import DCH.Unified.Merger.SiteWorklist.Layout
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.SiteWorklist
open PointerMachine HeapFrame DCH.Unified.JoinDelete CertRefine SplitterIO
open FingerTree24Mut (Step Item)
open FingerTree24SplitJoin (Rep)
open Splitter (physSplitter firstPtr lastPtr values)
open scoped Classical

open FingerTree24Mut (DLLAt optPtr)
open Splitter.ClosedTree (ops Op)
open FingerTree.Code.Flow

/-- A split reply supplies fingers but no cardinality. Recover a local
length from the item links before closing an open handle. -/
def bump := ops [.micro (.read 11 1 11), .ar .add 26 28 26]
def countLoop := repeatWhileNeq 11 27 27 bump.code
def initCount : Splitter.Micro := .seqList [
  .copy 24 11, .clear 27, .const 1 28, .const 0 26]
def count := Routine.seq 27 (initCount.toRoutine 27) countLoop

variable {s : Splitter.Mem} {a f : Rows 10} {p : ℕ} {es : Entries}

theorem countLoop_runs {s : Splitter.Mem} {xs : List ℕ} (links : DLLAt s.heap xs)
    (i : ℕ) (le : i ≤ xs.length) (ptr : s.reg 11 = optPtr xs[i]?)
    (acc : s.reg 26 = .scalar i) (nil : s.reg 27 = .nil) (one : s.reg 28 = .scalar 1) :
    ∃ t, countLoop.Runs s t (5*(xs.length-i)+1) s.size ∧ t.heap = s.heap ∧
      t.reg 26 = .scalar xs.length ∧ ∀ j, j ≠ 11 → j ≠ 26 → t.reg j = s.reg j := by
  rcases le.eq_or_lt with e | lt
  · subst i
    have stop : s.reg 11 = s.reg 27 := by simp [ptr,nil,optPtr]
    exact ⟨s,(whileNeq_done stop).mono (by omega) le_rfl,rfl,acc,fun _ _ _ => rfl⟩
  obtain ⟨r,lk,_,n⟩ := links i lt
  change r 1 = _ at n
  rw [List.getElem?_eq_getElem lt] at ptr
  change s.reg 11 = .ptr xs[i] at ptr
  let u := (s.put 11 (optPtr xs[i+1]?)).put 26 (.scalar ↑(i+1))
  have go : bump.code.Runs s u 3 s.size := by
    apply Op.sound
    simp +decide [bump,ops,Op.eval,Step.exec,Assignment.eval,Arithmetic.eval,
      u,Store.put,ptr,lk,n,one,acc]
  have keep (j : Fin 32) (x : j ≠ 11) (y : j ≠ 26) : u.reg j = s.reg j := by
    simp [u,Store.put,x,y]
  obtain ⟨t,run,h,c,k⟩ := countLoop_runs (s:=u) links (i+1) lt
    (by simp +decide [u,Store.put]) (by simp [u,Store.put])
    ((keep 27 (by decide) (by decide)).trans nil) ((keep 28 (by decide) (by decide)).trans one)
  have ne : s.reg 11 ≠ s.reg 27 := by simp [ptr,nil]
  exact ⟨t,(whileNeq_step ne go run).mono (by omega) (by have := go.output_size;omega),
    h,c,fun j x y => (k j x y).trans (keep j x y)⟩
termination_by xs.length-i
decreasing_by omega

theorem count_runs (r : Rep (s.reg 0) (s.reg 24) (s.reg 25) es p a)
    (heap : s.heap = a ∪ f) (sep : a.Disjoint f) :
    ∃ t xs, count.Runs s t (5*es.length+9) s.size ∧ values xs = es ∧
      Splitter.OpenTreeRep t xs p a f := by
  obtain ⟨xs,m,e,l,h⟩ := r.unpack
  have shape := Splitter.Full.shape m
  have lo : s.reg 24 = firstPtr xs := by
    simpa [FingerTree24SplitJoin.endWord,firstPtr] using l
  have hi : s.reg 25 = lastPtr xs := by
    simpa [FingerTree24SplitJoin.endWord,lastPtr] using h
  let u := (((s.put 11 (s.reg 24)).put 27 .nil).put 28 (.scalar 1)).put 26 (.scalar 0)
  have ini : (initCount.toRoutine 27).Runs s u 7 s.size := (Step.sound _ _ rfl).1
  let v := u.put 26 (.scalar xs.length)
  have op : Splitter.OpenTreeRep v xs p a f := by
    constructor <;> simp +decide [v,u,Store.put,heap,sep,lo,hi,shape]
  obtain ⟨t,go,ht,n,k⟩ := countLoop_runs (s:=u) op.links 0 (Nat.zero_le _)
    (by simp +decide [u,Store.put,lo,firstPtr,List.head?_eq_getElem?])
    (by simp [u,Store.put]) (by simp +decide [u,Store.put]) (by simp +decide [u,Store.put])
  have len : (xs.map Item.addr).length = es.length := by
    rw [← e,FingerTree24SplitJoin.entries,List.length_map,List.length_map]
  rw [len,Nat.sub_zero] at go
  refine ⟨t,xs,(Routine.seq_runs 27 ini go).mono (by omega) (max_le le_rfl le_rfl),
    e,?_,ht.trans heap,sep,?_,?_,by simpa using n,?_,?_⟩
  all_goals rw [k _ (by decide) (by decide)];simp +decide [u,Store.put,lo,hi,shape]

end DCH.Unified.Merger.SiteWorklist
