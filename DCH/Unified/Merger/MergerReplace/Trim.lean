module

public import DCH.Unified.Merger.MergerReplace.Oracle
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


namespace Probe
open FingerTree24Mut (K_del K_split C_del C_pot_del Tree24Model deleteItemRoutine optPtr)
open FingerTree24SplitJoin (Rep Model endWord entries)
open FingerTree24 (nextField)
open Splitter (values bank24)

/-- A successful query duplicates the pivot in two distinct item rows.
Read the successor before deleting the right copy. This version only
needs the two endpoint fingers, since the reply omits the subtree counts. -/
def advance : Splitter.Micro := .seqList [
  .copy 24 1,.read 1 nextField 24,.clear 27,.ifEq 24 27 (.clear 25) .skip]
def trim : Splitter.Code := .seq 27 (advance.toRoutine 27) (deleteItemRoutine.bank 8)
def trimCost := K_split*C_del+9

private theorem budget {w p q : ℕ} (bill : w+C_pot_del*q ≤ C_pot_del*p+C_del) :
    8+1+w+physSplitter.scale*q ≤ physSplitter.scale*p + trimCost := by
  have h := Nat.mul_le_mul_left K_split bill
  have z := Nat.le_mul_of_pos_left w (show 0 < K_split by unfold K_split;omega)
  change 8+1+w+K_del*K_split*q ≤ K_del*K_split*p + (K_split*C_del+9)
  unfold C_pot_del at h
  rw [Nat.mul_add,Nat.mul_add,← Nat.mul_assoc K_split K_del,← Nat.mul_assoc K_split K_del,
    Nat.mul_comm K_split K_del] at h
  omega

variable {s : Splitter.Mem} {p root : ℕ} {h f : Rows 10} {x : Item} {xs : List Item}

private theorem prep (tree : Tree24Model root (x::xs) p h) (heap : s.heap = h ∪ f)
    (lo : s.reg 24 = firstPtr (x::xs)) (hi : s.reg 25 = lastPtr (x::xs)) :
    ∃ u, (advance.toRoutine 27).Runs s u 8 s.size ∧ u.heap = s.heap ∧
      u.reg 0 = s.reg 0 ∧ u.reg 1 = .ptr x.addr ∧
      u.reg 24 = firstPtr xs ∧ u.reg 25 = lastPtr xs ∧
      ∀ i : Fin 32, 28 ≤ i.val → u.reg i = s.reg i := by
  obtain ⟨_,_,_,eq,_,_,_,_,dll,_⟩ := tree
  rw [eq] at dll
  obtain ⟨r,l,_,n⟩ := dll 0 (by simp)
  have lk : s.heap.lookup x.addr = some r := by
    rw [heap]
    exact (Finmap.lookup_union_left (Finmap.mem_of_lookup_eq_some l)).trans l
  have next : r nextField = firstPtr xs := by cases xs <;> exact n
  change s.reg 24 = .ptr x.addr at lo
  let u := ((s.put 1 (.ptr x.addr)).put 24 (firstPtr xs)).put 27 .nil
  have saved (i : Fin 32) (m : 28 ≤ i.val) : u.reg i = s.reg i := by
    have a : i ≠ 1 := by omega
    have b : i ≠ 24 := by omega
    have c : i ≠ 27 := by omega
    simp [u,Store.put,a,b,c]
  cases xs with
  | nil =>
    have ev : advance.exec s = some (u.put 25 .nil) := by
      simp +decide [advance,Step.seqList,Step.exec,u,Store.put,lo,lk,next,firstPtr,optPtr]
    refine ⟨_,(Step.sound _ _ ev).1,rfl,?_,?_,?_,?_,?_⟩
    · simp +decide [u,Store.put]
    · simp +decide [u,Store.put]
    · simp +decide [u,Store.put]
    · simp [Store.put,lastPtr,optPtr]
    intro i m
    simp only [Store.put,Function.update_of_ne (show i ≠ 25 by omega)]
    exact saved i m
  | cons y ys =>
    have ev : advance.exec s = some u := by
      simp +decide [advance,Step.seqList,Step.exec,u,Store.put,lo,lk,next,firstPtr,optPtr]
    refine ⟨u,(Step.sound _ _ ev).1,rfl,?_,?_,?_,?_,saved⟩ <;>
      simp +decide [u,Store.put,hi,lastPtr]

theorem trim_runs {es : List (ℝ × Word)} {v : ℝ × Word}
    (rep : Rep (s.reg 0) (s.reg 24) (s.reg 25) (v::es) p h)
    (heap : s.heap = h ∪ f) (sep : h.Disjoint f) :
    ∃ t g q w, trim.Runs s t w s.size ∧ t.heap = g ∪ f ∧ g.Disjoint f ∧
      Rep (t.reg 0) (t.reg 24) (t.reg 25) es q g ∧
      (∀ i : Fin 32, 28 ≤ i.val → t.reg i = s.reg i) ∧
      w+physSplitter.scale*q ≤ physSplitter.scale*p+trimCost := by
  obtain ⟨items,m,eq,first,last⟩ := rep.unpack
  cases items with
  | nil => contradiction
  | cons x xs =>
    rcases m with ⟨_,e,_⟩|⟨root,rd,tree⟩
    · contradiction
    obtain ⟨_,rfl⟩ := List.cons.inj eq
    have lastEq (ys : List Item) : endWord true ys = lastPtr ys := by simp [endWord,lastPtr]
    rw [lastEq] at last
    obtain ⟨u,go,hu,z,ptr,a,b,keep⟩ := prep tree heap
      (by simpa [firstPtr,endWord] using first) last
    obtain ⟨v,w,del,_,empty,live⟩ := FingerTree24Mut.deleteItemRoutine_runs
      (preI:=[]) (sufI:=xs) (tgt:=x) (s:=u.base (R:=24) (K:=8)) tree (hu.trans heap)
      sep (z.trans rd) ptr
    obtain ⟨t,run,ht,rt,_,save⟩ := bank24 (s:=u) del
    have out : ∃ g q, t.heap = g ∪ f ∧ g.Disjoint f ∧ Model (t.reg 0) xs q g ∧
        w+C_pot_del*q ≤ C_pot_del*p+C_del := by
      by_cases e : xs = []
      · obtain ⟨hf,r,cost⟩ := empty e
        exact ⟨∅,0,by simpa using ht.trans hf,fun _ m _ => Finmap.notMem_empty m,
          .inl ⟨rt.trans r,e,rfl,rfl⟩,by omega⟩
      obtain ⟨g,i,q,hv,dv,r,model,fee,_⟩ := live e
      exact ⟨g,q,ht.trans hv,dv,.inr ⟨i,rt.trans r,model⟩,fee⟩
    obtain ⟨g,q,out,dg,model,cost⟩ := out
    refine ⟨t,g,q,_,(Routine.seq_runs 27 go run).mono le_rfl (max_le le_rfl go.output_size),
      out,dg,?_,fun i m => (save i (by omega)).trans (keep i m),budget cost⟩
    rw [save 24 (by decide),save 25 (by decide),a,b]
    simpa [firstPtr,lastPtr,endWord,entries] using model.toRep

end Probe

end DCH.Unified.Merger.MergerReplace
