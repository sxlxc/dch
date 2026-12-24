module
public import DCH.Unified.Merger.SpineFront.PassagePins
public import DCH.Unified.Merger.SpineFront.CommitPins
import Mathlib.Tactic

/-! Publish both transition caches at the surviving pivot owner, leaving empty observations unchanged. -/
@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.SpineFront
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront DisjointCoreWindow PerturbCmp Filter SpineCore
open TieBookWrapper (Heap Row Split Name volume)
open DCH.JoinDelete.Physical (Directory)
open scoped Classical
open DisjointCoreCreate.Bridge Extract CutList

namespace Passage
open FingerTree24Mut (Step)
open TaggedLane Release


variable {s : Machine} {u v p lo hi : Loc} {vs pre xs : List Loc} {k f : Heap}
  {a b : Option Loc} {node loc : Row}

def write (i : Fin 140) (j : Fin 10) : Step 140 10 :=
  .ifEq i 0 .skip (guardedWrite 132 j i)

theorem write_exec {i : Fin 140} (j : Fin 10)
    (nil : s.reg 0 = .nil) (addr : s.reg 132 = optPtr p.shortcut) (word : s.reg i = value a)
    (live : ∀ n ∈ target p a, n ∈ s.heap) :
    (write i j).exec s = some {s with heap := updField s.heap (target p a) j (value a)} := by
  cases a with
  | none => simp [write,Step.exec,word,value,optPtr,nil,target]
  | some v =>
    have ne : s.reg i ≠ s.reg 0 := by simp [word,value,optPtr,nil]
    rw [write,Step.exec,ite_eq_right ne]
    exact guardedWrite_exec j nil addr word live

def commit : Step 140 10 := .seq (.clear 0) (.seq (write 111 8) (write 112 9))

theorem commit_exec (sp : Split s.heap k f)
    (addr : s.reg 132 = optPtr p.shortcut)
    (left : s.reg 111 = value (picked lo p hi vs false))
    (right : s.reg 112 = value (picked lo p hi vs true))
    (live : Live k lo p hi vs) :
    ∃ t, (commit.toRoutine 0).Runs s t 24 s.size ∧ Split t.heap (patch k lo p hi vs) f ∧
      t.size = s.size ∧ ∀ i, i ≠ 0 → t.reg i = s.reg i := by
  let a := s.put 0 .nil
  let v := picked lo p hi vs false
  let w := picked lo p hi vs true
  let b := {a with heap := updField a.heap (target p v) 8 (value v)}
  let t := {b with heap := updField b.heap (target p w) 9 (value w)}
  have spa : Split a.heap k f := sp
  have spb : Split b.heap (updField k (target p v) 8 (value v)) f :=
    spa.poke (live false) _ _
  have next (i) (m : i ∈ target p w) : i ∈ updField k (target p v) 8 (value v) := by
    rw [←Finmap.mem_keys,updField_keys,Finmap.mem_keys]
    exact live true i m
  have one := write_exec (s:=a) (i:=111) 8 rfl addr left
    (fun i m => by rw [spa.eq];exact Finmap.mem_union.mpr (.inl (live false i m)))
  have two := write_exec (s:=b) (i:=112) 9 rfl addr right
    (fun i m => by rw [spb.eq];exact Finmap.mem_union.mpr (.inl (next i m)))
  have call : commit.exec s = some t := by
    rw [commit,Step.exec,Step.exec,Option.bind_some]
    change (Step.seq ..).exec a = _
    rw [Step.exec,one,Option.bind_some]
    exact two
  have part : Split t.heap (patch k lo p hi vs) f := spb.poke next _ _
  refine ⟨t,(Step.sound _ 0 call).1.mono (by decide) le_rfl,part,?_,fun i ne => Function.update_of_ne ne ..⟩
  rw [Store.size,Store.size,part.size,sp.size,patch_keys]

theorem commit_full {s : Full} {owned : Heap}
    (sp : Split s.heap owned (k ∪ f)) (sep : k.Disjoint f)
    (addr : (core s).reg 132 = optPtr p.shortcut)
    (left : (core s).reg 111 = value (picked lo p hi vs false))
    (right : (core s).reg 112 = value (picked lo p hi vs true))
    (live : Live k lo p hi vs) :
    ∃ t, ((commit.toRoutine 0).bank R_win).Runs s t 24 s.size ∧
      Split t.heap owned (patch k lo p hi vs ∪ f) ∧
      (patch k lo p hi vs).Disjoint f ∧ t.size = s.size ∧
      ∀ i : Fin 140, i ≠ 0 → (core t).reg i = (core s).reg i := by
  obtain ⟨part,dis⟩ := sp.swap sep
  obtain ⟨z,go,out,sz,keep⟩ := commit_exec (s:=core s) part addr left right live
  let extra := s.extra (R:=140) (K:=R_win)
  have call := (commit.toRoutine 0).bank_runs extra go
  rw [show (core s).extend extra = s from Store.extend_base _] at call
  refine ⟨_,call,(out.swap dis).1,(out.swap dis).2,sz,?_⟩
  rw [show core (z.extend extra) = z from Store.base_extend ..]
  exact keep


end Passage
end DCH.Unified.Merger.SpineFront
