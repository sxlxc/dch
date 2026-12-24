module

public import DCH.Unified.Merger.SiteWorklist.Gather
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.SiteWorklist
open PointerMachine HeapFrame DCH.Unified.JoinDelete CertRefine SplitterIO
open FingerTree24Mut (Step Item)
open FingerTree24SplitJoin (Rep)
open Splitter (physSplitter firstPtr lastPtr values)
open scoped Classical

namespace Harvest
open Fusion

variable {s : State} {base g f h : Rows 10} {x : Site} {xs ys : List Site}
    {bs : List Span} {i : ℕ}

def decode (base : Rows 10) (x : Site) : Span :=
  let atPtr := fun w => match w with
    | Word.ptr j => (base.lookup j).getD (fun _ => .nil)
    | _ => fun _ => .nil
  encode x (atPtr x.cell.leftBound) (atPtr x.cell.rightBound)

def Usable (base : Rows 10) (x : Site) :=
  x.cell.polarity = true → x.cell.closed = true ∧ x.cell.splitterHandle = .nil ∧
    ∃ a b, Ends base x a b

def gatherIf := ifEq (R:=48) (F:=10) 12 33 (forward.toRoutine 33) gather
def step : Code := .seq 33 ((Step.read 35 5 12).toRoutine 33) gatherIf
def loop : Code := repeatWhileNeq 35 33 33 step
def fee := collect.cost+fold.cost+6
def solids (xs : List Site) := xs.filter fun x => !x.cell.polarity
def spans (base : Rows 10) (xs : List Site) :=
  (xs.filter (fun x => x.cell.polarity)).map (decode base)
def combine (xs ys : List Span) := xs.foldl (fun acc x => put x acc) ys
def Rel (x y : Site) := ∃ w, y = archived x w

theorem step_runs (q : Queue base s (x::xs) ys bs) (ok : Usable base x) :
    ∃ t back, step.Runs s t fee (s.size+1) ∧
      List.Forall₂ Rel (solids [x]) back ∧
      Queue base t xs (back++ys) (combine (spans base [x]) bs) := by
  let u := s.put 12 (Splitter.bitWord x.cell.polarity)
  have ev : (Step.read 35 5 12).exec s = some u := by
    obtain ⟨_,_,_,_,_,pending⟩ := q
    generalize cur : s.reg 35 = p at pending
    generalize heap : s.heap = y at pending
    cases pending
    simp [Step.exec,cur,heap,SiteRow.row,u]
  have go : ((Step.read 35 5 12 : Micro).toRoutine 33).Runs s u 1 s.size :=
    (Step.sound _ _ ev).1
  have z : u.reg 33 = .nil := q.1
  have baseQ : Queue base u (x::xs) ys bs := q
  have sz : u.size = s.size := rfl
  cases h : x.cell.polarity
  · obtain ⟨t,run,post⟩ := forward_runs baseQ
    have eq : u.reg 12 = u.reg 33 := by simp [u,Store.put,h,Splitter.bitWord,q.1]
    refine ⟨t,[archived x (s.reg 32)],(Routine.seq_runs 33 go (ifEq_true eq run)).mono
      (by decide) (by omega),?_,?_⟩
    · simp [solids,h]; exact ⟨_,rfl⟩
    simpa [spans,h,combine,show u.reg 32 = s.reg 32 from rfl] using post
  obtain ⟨closed,nil,a,b,ends⟩ := ok h
  obtain ⟨t,run,post⟩ := gather_runs baseQ ends closed nil
  have eq : u.reg 12 ≠ u.reg 33 := by simp [u,Store.put,h,Splitter.bitWord,q.1]
  have dec : decode base x = encode x a b := by
    obtain ⟨⟨i,l,k⟩,⟨j,r,v⟩⟩ := ends
    simp [decode,l,r,k,v]
  exact ⟨t,[],(Routine.seq_runs 33 go (ifEq_false eq run)).mono (by unfold fee;omega)
    (by omega),by simp [solids,h],by simpa [spans,h,combine,dec] using post⟩

theorem concat {a b c d : List Site} (l : List.Forall₂ Rel a b) (r : List.Forall₂ Rel c d) :
    List.Forall₂ Rel (a++c) (b++d) := by
  induction l with
  | nil => exact r
  | cons h _ ih => exact .cons h ih

theorem loop_runs (q : Queue base s xs ys bs) (ok : ∀ x ∈ xs, Usable base x) :
    ∃ t back, loop.Runs s t ((fee+2)*xs.length+1) (s.size+xs.length) ∧
      List.Forall₂ Rel (solids xs.reverse) back ∧
      Queue base t [] (back++ys) (combine (spans base xs) bs) := by
  induction xs generalizing s ys bs with
  | nil =>
    have p : s.reg 35 = .nil := by
      obtain ⟨_,_,_,_,_,pending⟩ := q
      generalize s.reg 35 = w at pending ⊢
      generalize s.heap = y at pending
      cases pending;rfl
    exact ⟨s,[],(whileNeq_done (p.trans q.1.symm)).mono (by simp) (by simp),.nil,q⟩
  | cons x xs ih =>
    have ne : s.reg 35 ≠ s.reg 33 := by
      obtain ⟨n,_,_,_,_,pending⟩ := q
      generalize s.reg 35 = w at pending ⊢
      generalize s.heap = y at pending
      cases pending;simp [n]
    obtain ⟨u,p,go,one,post⟩ := step_runs q (ok _ List.mem_cons_self)
    obtain ⟨t,b,run,rel,fin⟩ := ih post (fun y m => ok _ (.tail _ m))
    have sz := go.output_size
    refine ⟨t,b++p,(whileNeq_step ne go run).mono
      (by rw [List.length_cons,Nat.mul_succ];omega) (by rw [List.length_cons];omega),?_,?_⟩
    · rw [List.reverse_cons,solids,List.filter_append]
      exact concat rel one
    rw [show x::xs = [x]++xs from rfl,List.append_assoc]
    simpa only [spans,List.filter_append,List.map_append,combine,List.foldl_append] using fin

end Harvest

end DCH.Unified.Merger.SiteWorklist
