module
public import DCH.Unified.Merger.DisjointCoreWindow.ArchivePair
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreWindow
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront
open TieBookWrapper (Heap Row Split Name volume)
open DCH.JoinDelete.Physical (Directory)
open FingerTree24Mut (Step)
open InitLane (Wide)
open scoped Classical

namespace ArchivePath
abbrev State := Store 124 10
abbrev Port := Fin 124

def optionalWrite (i : Fin 124) (j : Fin 10) (k : Fin 124) : Step 124 10 :=
  .ifEq i 0 .skip (.write i j k)

def unlink (j : Fin 124) : Step 124 10 := .seqList [
  .read j 0 1,.read j 1 2,optionalWrite 1 1 2,optionalWrite 2 0 1,
  .ifEq j 3 (.copy 2 3) .skip,.ifEq j 4 (.copy 2 4) .skip]

def heads (s : State) (a : Lists) :=
  s.reg 0 = .nil ∧ s.reg 3 = front (a false) ∧ s.reg 4 = front (a true)
def keep (s t : State) := ∀ j : Fin 124, 5 ≤ j.val → t.reg j = s.reg j

variable {s : State} {h f : Heap} {a : Lists} {i : ℕ} {p q : Option ℕ}

theorem optional_exec {x y : Fin 124} (j : Fin 10) (nil : s.reg 0 = .nil)
    (ptr : s.reg x = optPtr p) (val : s.reg y = optPtr q)
    (live : ∀ k, p = some k → k ∈ s.heap.keys) :
    (optionalWrite x j y).exec s = some {s with heap := updField s.heap p j (optPtr q)} := by
  cases p with
  | none => simp [optionalWrite,Step.exec,nil,ptr,optPtr]
  | some k =>
    obtain ⟨r,rd⟩ := Finmap.mem_iff.mp (Finmap.mem_keys.mp (live k rfl))
    simp [optionalWrite,Step.exec,nil,ptr,optPtr,rd,val,updField]

theorem unlink_exec {j : Fin 124} (entry : s.reg j = .ptr i) (safe : 5 ≤ j.val)
    (sp : Split s.heap h f) (c : Chains h a) (top : heads s a) (rm : Removed h a i p q) :
    ∃ t, (unlink j).exec s = some t ∧ Split t.heap (excise h p q) f ∧
      heads t (delete a i) ∧ keep s t := by
  obtain ⟨nil,left,right⟩ := top
  obtain ⟨r,lk,prev,next⟩ := rm.read
  let u := (s.put 1 (optPtr p)).put 2 (optPtr q)
  let v := {u with heap := updField u.heap p 1 (optPtr q)}
  let w := {v with heap := updField v.heap q 0 (optPtr p)}
  let t := (w.put 3 (redirectHead (s.reg 3) i q)).put 4 (redirectHead (s.reg 4) i q)
  have mem (k) (m : k ∈ both a) : k ∈ s.heap.keys := by
    rw [sp.eq,Finmap.mem_keys];exact Finmap.mem_union.mpr (.inl (c.mem m))
  have one := optional_exec (s:=u) (p:=p) (q:=q) (x:=1) (y:=2) 1 nil rfl rfl
    (fun k e => mem _ (rm.before k e))
  have two := optional_exec (s:=v) (p:=q) (q:=p) (x:=2) (y:=1) 0 nil rfl rfl
    (fun k e => by simpa [v,u,Store.put] using mem _ (rm.after k e))
  have h1 : (Step.read j 0 1).exec s = some (s.put 1 (optPtr p)) := by
    simp [Step.exec,entry,sp.read lk,prev]
  have h2 : (Step.read j 1 2).exec (s.put 1 (optPtr p)) = some u := by
    have ne : j ≠ 1 := by omega
    simp [u,Store.put,Step.exec,ne,entry,sp.read lk,next]
  refine ⟨t,?_,?_,⟨nil,?_,?_⟩,?_⟩
  · unfold unlink
    simp only [Step.seqList]
    rw [Step.exec,h1,Option.bind_some,Step.exec,h2,Option.bind_some,Step.exec,one,Option.bind_some,
      Step.exec,two,Option.bind_some]
    change (Step.seq (.ifEq j 3 (.copy 2 3) .skip) (.ifEq j 4 (.copy 2 4) .skip)).exec w = some t
    have cur : w.reg j = .ptr i := by
      change Function.update (Function.update s.reg 1 (optPtr p)) 2 (optPtr q) j = _
      rw [Function.update_of_ne (show j ≠ 2 by omega),Function.update_of_ne (show j ≠ 1 by omega),entry]
    have z : w.reg 2 = optPtr q := rfl
    have update (v : State) (k : Fin 124) (c : v.reg j = .ptr i) (n : v.reg 2 = optPtr q) :
        (Step.ifEq j k (.copy 2 k) .skip).exec v =
          some (v.put k (redirectHead (v.reg k) i q)) := by
      by_cases hit : v.reg k = .ptr i
      · simp [Step.exec,c,n,hit,redirectHead]
      simp only [Step.exec,c,ite_eq_right (Ne.symm hit),redirectHead,ite_eq_right hit]
      simp [Store.put]
    rw [Step.exec,update w 3 cur z,Option.bind_some,update _ 4 (by
      change Function.update w.reg 3 _ j = _
      rw [Function.update_of_ne (show j ≠ 3 by omega),cur]) (by exact z)]
    rfl
  · exact (sp.poke (fun _ e => c.mem (rm.before _ e)) _ _).poke (fun k e => by
      rw [← Finmap.mem_keys,updField_keys,Finmap.mem_keys];exact c.mem (rm.after k e)) _ _
  · rw [rm.heads,← left];rfl
  · rw [rm.heads,← right];rfl
  intro k m
  simp [t,w,v,u,Store.put,show k ≠ 1 by omega,show k ≠ 2 by omega,
    show k ≠ 3 by omega,show k ≠ 4 by omega]

end ArchivePath

end DCH.Unified.Merger.DisjointCoreWindow
