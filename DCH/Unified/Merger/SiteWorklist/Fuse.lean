module

public import DCH.Unified.Merger.SiteWorklist.FuseStep
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.SiteWorklist
open PointerMachine HeapFrame DCH.Unified.JoinDelete CertRefine SplitterIO
open FingerTree24Mut (Step Item)
open FingerTree24SplitJoin (Rep)
open Splitter (physSplitter firstPtr lastPtr values)
open scoped Classical

namespace Fusion
open DCH.Merger

def loop : Code := repeatWhileNeq 32 33 33 (fold.toRoutine 33)
def start : Micro := .seq (.clear 33) (.clear 34)
def routine : Code := .seq 33 (start.toRoutine 33) loop

variable {s : State} {base g : Rows 10} {xs ys : List Span}

theorem loop_runs (nil : s.reg 33 = .nil)
    (pending : Link g (s.reg 32) xs s.heap) (out : Link base (s.reg 34) ys g) :
    ∃ t, loop.Runs s t ((fold.cost+2)*xs.length+1) s.size ∧ t.reg 32 = .nil ∧
      Link base (t.reg 34) (xs.foldl (fun acc x => put x acc) ys) t.heap := by
  induction xs generalizing ys g s with
  | nil =>
    generalize e : s.reg 32 = w at pending
    generalize h : s.heap = f at pending
    cases pending
    exact ⟨s,(whileNeq_done (e.trans nil.symm)).mono (by simp) le_rfl,e,h.symm ▸ out⟩
  | cons x xs ih =>
    generalize e : s.reg 32 = w at pending
    generalize h : s.heap = f at pending
    cases pending with
    | cons tail fresh =>
      obtain ⟨k,todo,done_⟩ := out.swap tail
      obtain ⟨u,go,next,n,acc⟩ := fold_runs e nil h fresh done_
      obtain ⟨_,acc',todo'⟩ := todo.swap acc
      obtain ⟨t,run,empty,post⟩ := ih n (by rw [next];exact todo') acc'
      have ne : s.reg 32 ≠ s.reg 33 := by simp [e,nil]
      have := go.output_size
      exact ⟨t,(whileNeq_step ne go run).mono (by rw [List.length_cons,Nat.mul_add,Nat.mul_one];omega)
        (by omega),empty,post⟩

variable {S T : Finset Point} {H : Finset Shortcut} {bs : List (SiteBand S T H)}

theorem encode (c : Codec S T H) (bs : List (SiteBand S T H)) :
    (bs.map c.pack).reverse.foldl (fun acc x => put x acc) [] =
      (SiteBand.fuse bs).map c.pack := by
  induction bs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.map_cons,List.reverse_cons,List.foldl_append,ih,List.foldl_cons,List.foldl_nil,
      c.put_eq]
    rfl

theorem routine_runs (c : Codec S T H)
    (rep : Link base (s.reg 32) (bs.map c.pack).reverse s.heap) :
    ∃ t, routine.Runs s t ((fold.cost+2)*bs.length+5) s.size ∧ t.reg 32 = .nil ∧
      Link base (t.reg 34) ((SiteBand.fuse bs).map c.pack) t.heap := by
  let u := (s.put 33 .nil).put 34 .nil
  have ini : (start.toRoutine 33).Runs s u 3 s.size := (Step.sound _ _ rfl).1
  have saved : Link base (u.reg 34) [] base := by rw [show u.reg 34 = .nil from rfl]; exact .nil
  obtain ⟨t,run,empty,post⟩ := loop_runs (s:=u) (by simp +decide [u,Store.put])
    (xs:=(bs.map c.pack).reverse) rep saved
  rw [List.length_reverse,List.length_map] at run
  rw [encode] at post
  exact ⟨t,(Routine.seq_runs 33 ini run).mono (by omega) (max_le le_rfl le_rfl),empty,post⟩

theorem certified {U : Finset Point} {l r : ℝ} (c : Codec S T H)
    (rep : Link base (s.reg 32) (bs.map c.pack).reverse s.heap)
    (tile : SiteBand.Tiling U l r bs) (roof : RoofSite S T U H l r) :
    ∃ t, routine.Runs s t ((fold.cost+2)*bs.length+5) s.size ∧
      Link base (t.reg 34) ((SiteBand.fuse bs).map c.pack) t.heap ∧
      SiteBand.Fused U l r (SiteBand.fuse bs) := by
  obtain ⟨t,go,_,post⟩ := routine_runs c rep
  exact ⟨t,go,post,SiteBand.fuse_correct tile roof⟩

end Fusion

end DCH.Unified.Merger.SiteWorklist
