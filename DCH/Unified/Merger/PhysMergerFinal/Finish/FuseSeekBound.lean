module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.FuseProgram
import Mathlib.Tactic

/-! Read an oriented endpoint marker from an ordinary descriptor or a routed cut. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Finish.Fuse.Seek
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreBack DisjointCoreCreate SymbolicCreate
open TieBookWrapper (Heap Row Split Mem Code Micro)
open FingerTree24Mut (Step)
open PerturbCmp Filter
open scoped Classical
set_option maxRecDepth 4096
set_option maxHeartbeats 800000
variable {h g f : Heap} {root i j : ℕ} {d : Bool} {l r v : Loc} {vs : List Loc}
  {top : Option ℕ} {s : Mem} {c : Cut}

variable {p q : Option ℕ} {a z : Loc} {x : Data} {pre tail : List Loc}

open DisjointCoreWindow
variable {cs left right : List Cut} {u : Cut} {b : Bool} {row : Row}

open Chord
variable {I : Params → Inputs} {y : Loc} {xs ys past mid rest : List Loc}
  {base : Heap} {gone : List Cut} {n : ℕ}

variable {k : Heap} {t : Mem}

open MarkerGap
variable {S T : Finset Point} {H : Finset Shortcut} {gap : MarkerGap S T H}
  {w : Shortcut} {τ : Params}


def Slot (h : Heap) (a : ℕ) (j : Fin 10) (w : Word) :=
  ∃ r, h.lookup a = some r ∧ r j = w

def tip (east : Bool) (c : Cut) := if east then c.right else c.left

def along (east : Bool) : Fin 10 := if east then 1 else 3

def rail (east : Bool) : Fin 10 := if east then 9 else 8

def exitField (east : Bool) : Fin 10 := if east then 3 else 2

def pointField (east : Bool) : Fin 10 := if east then 1 else 0

def bound (east : Bool) : Micro := .seqList [
  .read 0 0 4,.read 0 2 5,.clear 6,.const 0 7,.clear 15,
  .ifEq 4 7 (.read 5 (pointField east) 8) (.seq (.read 5 4 6)
    (.ifEq 6 15 (.read 5 (exitField east) 8) (.read 6 (rail east) 8))),
  .read 8 6 0]

def Holds (s t : Mem) : Prop :=
  t.heap = s.heap ∧ t.reg 1 = s.reg 1 ∧ t.reg 2 = s.reg 2 ∧ t.reg 3 = s.reg 3

theorem Holds.trans {z : Mem} (a : Holds s t) (b : Holds t z) : Holds s z :=
  ⟨b.1.trans a.1,b.2.1.trans a.2.1,b.2.2.1.trans a.2.2.1,b.2.2.2.trans a.2.2.2⟩

inductive Load (h : Heap) (east : Bool) (i : ℕ) (v : Loc) : Word → Prop
| equality {j : ℕ} (kind : Slot h i 0 (.scalar 0)) (line : Slot h i 2 (.ptr j))
    (cache : Slot h j (pointField east) (.ptr v.cache)) : Load h east i v .nil
| edge {j : ℕ} (kind : Slot h i 0 (.scalar 2)) (line : Slot h i 2 (.ptr j))
    (route : Slot h j 4 .nil)
    (cache : Slot h j (exitField east) (.ptr v.cache)) : Load h east i v .nil
| cut {j k : ℕ} (kind : Slot h i 0 (.scalar 2)) (line : Slot h i 2 (.ptr j))
    (route : Slot h j 4 (.ptr k))
    (cache : Slot h k (rail east) (.ptr v.cache)) : Load h east i v (.ptr k)

variable {east : Bool} {code : Word}

theorem bound_runs (a : Load s.heap east i v code)
    (back : Slot s.heap v.cache 6 (.ptr v.addr))
    (cur : s.reg 0 = .ptr i) :
    ∃ t, ((bound east).toRoutine 8).Runs s t 17 s.size ∧ Holds s t ∧
      t.reg 0 = .ptr v.addr ∧ t.reg 6 = code ∧ t.reg 8 = .ptr v.cache ∧ t.reg 15 = .nil := by
  obtain ⟨_,lk,f⟩ := back
  have cost : (bound east).cost ≤ 17 := by cases east <;> decide
  cases a with
  | @equality j kind line cache =>
    obtain ⟨_,rd,cls⟩ := kind
    obtain ⟨_,rd',addr⟩ := line
    cases Option.some.inj (rd.symm.trans rd')
    obtain ⟨_,get,ptr⟩ := cache
    let u := (((((s.put 4 (.scalar 0)).put 5 (.ptr j)).put 6 .nil).put 7 (.scalar 0)).put 15 .nil)
    let t := (u.put 8 (.ptr v.cache)).put 0 (.ptr v.addr)
    have ok : (bound east).exec s = some t := by
      simp +decide [t,u,bound,Step.seqList,Step.exec,Store.put,cur,rd,cls,addr,get,ptr,lk,f]
    exact ⟨_,(Step.sound _ _ ok).1.mono cost le_rfl,⟨rfl,rfl,rfl,rfl⟩,rfl,rfl,rfl,rfl⟩
  | @edge j kind line route cache =>
    obtain ⟨_,rd,cls⟩ := kind
    obtain ⟨_,rd',addr⟩ := line
    cases Option.some.inj (rd.symm.trans rd')
    obtain ⟨_,get,ptr⟩ := cache
    obtain ⟨_,get',no⟩ := route
    cases Option.some.inj (get.symm.trans get')
    let u := (((((s.put 4 (.scalar 2)).put 5 (.ptr j)).put 6 .nil).put 7 (.scalar 0)).put 15 .nil)
    let t := ((u.put 6 .nil).put 8 (.ptr v.cache)).put 0 (.ptr v.addr)
    have ok : (bound east).exec s = some t := by
      norm_num [t,u,bound,Step.seqList,Step.exec,Store.put,cur,rd,cls,addr,get,no,ptr,lk,f]
    exact ⟨_,(Step.sound _ _ ok).1.mono cost le_rfl,⟨rfl,rfl,rfl,rfl⟩,rfl,rfl,rfl,rfl⟩
  | @cut j k kind line route cache =>
    obtain ⟨_,rd,cls⟩ := kind
    obtain ⟨_,rd',addr⟩ := line
    cases Option.some.inj (rd.symm.trans rd')
    obtain ⟨_,get,ptr⟩ := cache
    obtain ⟨_,rte,id⟩ := route
    let u := (((((s.put 4 (.scalar 2)).put 5 (.ptr j)).put 6 .nil).put 7 (.scalar 0)).put 15 .nil)
    let t := ((u.put 6 (.ptr k)).put 8 (.ptr v.cache)).put 0 (.ptr v.addr)
    have ok : (bound east).exec s = some t := by
      norm_num [t,u,bound,Step.seqList,Step.exec,Store.put,cur,rd,cls,addr,get,ptr,lk,f,rte,id]
    exact ⟨_,(Step.sound _ _ ok).1.mono cost le_rfl,⟨rfl,rfl,rfl,rfl⟩,rfl,rfl,rfl,rfl⟩

end DCH.Unified.Merger.PhysMergerFinal.Finish.Fuse.Seek
