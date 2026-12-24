module

public import DCH.Unified.Merger.SiteWorklist.Count
public import DCH.Unified.Merger.SiteWorklist.Banks
public import DCH.Unified.Merger.SiteWorklist.Oracle
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.SiteWorklist
open PointerMachine HeapFrame DCH.Unified.JoinDelete CertRefine SplitterIO
open FingerTree24Mut (Step Item)
open FingerTree24SplitJoin (Rep)
open Splitter (physSplitter firstPtr lastPtr values)
open scoped Classical

/-- The resumed case skips both the length walk and the close. -/
def arm : Code := ifEq 40 33 ((Routine.seq 27 count physSplitter.close).bank 16)
  (.skip _ _)

def opening (x : Site) :=
  if x.cell.closed then 0 else (physSplitter.C+10)*(1+x.inner.length)

def Compatible (x : Site) (a : Rows 10) (c : ProtectedColoring x.inner.length) :=
  if x.cell.closed then
    ∃ old, physSplitter.closed x.cell.splitterHandle x.inner old x.phi a ∧ old.Shrinks c
  else x.Owns a

variable {s : State} {a f : Rows 10} {x : Site} {c : ProtectedColoring x.inner.length}

theorem arm_runs (ld : Loaded s x.cell) (nil : s.reg 33 = .nil)
    (ok : Compatible x a c) (heap : s.heap = a ∪ f) (sep : a.Disjoint f) :
    ∃ t h old p k, arm.Runs s t k (f.keys.card + physSplitter.C*(1+x.inner.length)) ∧
      t.heap = h ∪ f ∧ h.Disjoint f ∧ physSplitter.closed (t.reg 0) x.inner old p h ∧
      old.Shrinks c ∧ saved s t ∧ k+p ≤ x.phi+opening x+1 := by
  cases mode : x.cell.closed with
  | true =>
    simp only [Compatible,mode,ite_true] at ok
    obtain ⟨old,r,hist⟩ := ok
    have ne : s.reg 40 ≠ s.reg 33 := by simp [ld.mode,mode,Splitter.bitWord,nil]
    have sz : s.size ≤ f.keys.card + physSplitter.C*(1+x.inner.length) := by
      rw [Store.size,heap,FingerTree24Mut.rows_union_card sep]
      have := physSplitter.space r
      omega
    rw [←ld.root] at r
    exact ⟨s,a,old,x.phi,1,(ifEq_false ne (Routine.skip_runs s)).mono le_rfl
      (by omega),heap,sep,r,hist,fun _ _ => rfl,by omega⟩
  | false =>
    simp only [Compatible,Site.Owns,mode,Bool.false_eq_true,ite_false] at ok
    obtain ⟨p,r,phi⟩ := ok
    have rep : Rep ((low s).reg 0) ((low s).reg 24) ((low s).reg 25) x.inner p a := by
      rw [show (low s).reg 0 = _ from ld.root,show (low s).reg 24 = _ from ld.first,
        show (low s).reg 25 = _ from ld.last]
      exact r
    obtain ⟨u,xs,go,eq,tree⟩ := count_runs rep heap sep
    obtain ⟨v,q,h,k,run,hv,d,closed,price⟩ := physSplitter.close_runs tree
    have len := Splitter.ClosedTree.size_eq eq
    rw [len] at run price
    rw [eq] at closed
    have e : s.reg 40 = s.reg 33 := by simp [ld.mode,mode,nil,Splitter.bitWord]
    have bound := (SplitterIO.model tree.shape).card_le
    have sz : s.size ≤ f.keys.card + physSplitter.C*(1+x.inner.length) := by
      have b := Nat.mul_le_mul_right (1+x.inner.length)
        (show 1000 ≤ physSplitter.C from Splitter.Full.cap_min)
      rw [Store.size,heap,FingerTree24Mut.rows_union_card sep];omega
    have br := Routine.bank_runs _ (s.extra (R:=32) (K:=16)) (Routine.seq_runs 27 go run)
    unfold low at br
    rw [Store.extend_base] at br
    have sz' : (s.base (R:=32) (K:=16)).size = s.size := rfl
    refine ⟨_,h,_,q,_,(ifEq_true e br).mono le_rfl (by omega),hv,d,closed,
      ⟨Nat.le_of_lt_succ c.redEnd.isLt,Nat.zero_le _⟩,?_,?_⟩
    · intro i hi
      let j : Fin 16 := ⟨i.val-32,by omega⟩
      have e : i = Fin.natAdd 32 j := Fin.ext (by simp [j];omega)
      rw [e]
      simp [Store.extend,Store.extra]
    simp only [opening,mode,Bool.false_eq_true,ite_false,Nat.add_mul,phi]
    omega

/-- Boundary field 2 faces right and field 3 faces left. -/
def load : Micro := .seq (.read 35 2 4) (.read 36 3 5)

def Facing (f : Rows 10) (x : SiteRow) (l r : Word) :=
  ∃ i j u v, x.leftBound = .ptr i ∧ x.rightBound = .ptr j ∧
    f.lookup i = some u ∧ f.lookup j = some v ∧ u 2 = l ∧ v 3 = r

theorem load_runs {x : SiteRow} {l r : Word} (left : s.reg 35 = x.leftBound)
    (right : s.reg 36 = x.rightBound) (face : Facing f x l r)
    (heap : s.heap = a ∪ f) (sep : a.Disjoint f) :
    ∃ t, (load.toRoutine 33).Runs s t 3 s.size ∧ t.heap = s.heap ∧
      t.reg 0 = s.reg 0 ∧ t.reg 4 = l ∧ t.reg 5 = r ∧ saved s t := by
  obtain ⟨i,j,u,v,e,d,b,c,rfl,rfl⟩ := face
  have read {i row} (h : f.lookup i = some row) : s.heap.lookup i = some row := by
    rw [heap,Finmap.lookup_union_right (fun m => sep i m (Finmap.mem_of_lookup_eq_some h)),h]
  let t := (s.put 4 (u 2)).put 5 (v 3)
  have ev : load.exec s = some t := by
    simp +decide [load,Step.exec,Store.put,t,left,right,e,d,read b,read c]
  refine ⟨t,(Step.sound _ _ ev).1,rfl,by simp +decide [t,Store.put],
    by simp +decide [t,Store.put],by simp [t,Store.put],?_⟩
  intro i hi
  simp [t,Store.put,Function.update_of_ne (show i ≠ 4 by omega),
    Function.update_of_ne (show i ≠ 5 by omega)]

end DCH.Unified.Merger.SiteWorklist
