module
public import DCH.Unified.Merger.SpineFront.SlabAccess
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.SpineFront
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront DisjointCoreWindow PerturbCmp Filter SpineCore
open TieBookWrapper (Heap Row Split Name volume)
open DCH.JoinDelete.Physical (Directory)
open scoped Classical

open FingerTree24Mut (Step)
open Extract

def guardedWrite (i : Fin 140) (j : Fin 10) (k : Fin 140) : Step 140 10 :=
  .ifEq i 0 .skip (.write i j k)

/-- Ports 2 and 3 contain the replacement guards for the east and west cuts. -/
def repoint : Step 140 10 :=
  .seq (.clear 0) (.seq
    (.ifEq 132 133 .skip (guardedWrite 133 8 2))
    (.ifEq 132 131 .skip (guardedWrite 131 9 3)))

def guardTarget (pivot neighbor : Loc) :=
  if pivot.shortcut = neighbor.shortcut then none else neighbor.shortcut

theorem guardTarget_eq_some {pivot neighbor : Loc} {i : ℕ} :
    guardTarget pivot neighbor = some i ↔ pivot.shortcut ≠ some i ∧ neighbor.shortcut = some i := by
  unfold guardTarget
  split <;> grind

def retarget (h : Heap) (lo pivot hi : Loc) (west east : ℕ) :=
  updField (updField h (guardTarget pivot hi) 8 (.ptr west)) (guardTarget pivot lo) 9 (.ptr east)

variable {s : Machine} {h f : Heap} {lo pivot hi : Loc} {w e : ℕ} {pkt : Word}

theorem guardedWrite_exec {p : Option ℕ} {i k : Fin 140} {v : Word} (j : Fin 10)
    (nil : s.reg 0 = .nil) (addr : s.reg i = optPtr p) (word : s.reg k = v)
    (live : ∀ n ∈ p, n ∈ s.heap) :
    (guardedWrite i j k).exec s = some {s with heap := updField s.heap p j v} := by
  cases p with
  | none => simp [guardedWrite,Step.exec,nil,addr,optPtr]
  | some n =>
    obtain ⟨_,rd⟩ := Finmap.mem_iff.mp (live _ rfl)
    simp [guardedWrite,Step.exec,nil,addr,optPtr,rd,word,updField]

theorem guardWrite_exec {p q : Option ℕ} {i k : Fin 140} {v : Word} (j : Fin 10)
    (nil : s.reg 0 = .nil) (pivot : s.reg 132 = optPtr p)
    (addr : s.reg i = optPtr q) (word : s.reg k = v)
    (live : ∀ n ∈ (if p = q then none else q), n ∈ s.heap) :
    (Step.ifEq 132 i .skip (guardedWrite i j k)).exec s =
      some {s with heap := updField s.heap (if p = q then none else q) j v} := by
  have same : s.reg 132 = s.reg i ↔ p = q := by
    rw [pivot,addr]
    cases p <;> cases q <;> simp [optPtr]
  by_cases eq : p = q
  · rw [Step.exec,ite_eq_left (same.mpr eq),ite_eq_left eq]
    rfl
  rw [Step.exec,ite_eq_right (mt same.mp eq),ite_eq_right eq]
  exact guardedWrite_exec j nil addr word (by simpa only [ite_eq_right eq] using live)

theorem repoint_exec (sp : Split s.heap h f) {x : Data}
    (cand : Candidates (bank s) x lo pivot hi pkt) (west : s.reg 2 = .ptr w) (east : s.reg 3 = .ptr e)
    (left : ∀ i ∈ guardTarget pivot lo, i ∈ h) (right : ∀ i ∈ guardTarget pivot hi, i ∈ h) :
    ∃ t, repoint.exec s = some t ∧ Split t.heap (retarget h lo pivot hi w e) f ∧
      ∀ i, i ≠ 0 → t.reg i = s.reg i := by
  let a := s.put 0 .nil
  let b := {a with heap := updField a.heap (guardTarget pivot hi) 8 (.ptr w)}
  have same (i : Fin 140) (ne : i ≠ 0) : a.reg i = s.reg i := Function.update_of_ne ne ..
  have spa : Split a.heap h f := sp
  have spb : Split b.heap (updField h (guardTarget pivot hi) 8 (.ptr w)) f :=
    spa.poke right _ _
  have next (i) (m : i ∈ guardTarget pivot lo) : i ∈ updField h (guardTarget pivot hi) 8 (.ptr w) := by
    rw [←Finmap.mem_keys,updField_keys,Finmap.mem_keys]
    exact left i m
  have one := guardWrite_exec (s:=a) (i:=133) (k:=2) 8 rfl cand.center cand.east
    (v:=.ptr w) west (fun i m => by rw [spa.eq];exact Finmap.mem_union.mpr (.inl (right i m)))
  have two := guardWrite_exec (s:=b) (i:=131) (k:=3) 9 rfl cand.center cand.west
    (v:=.ptr e) east (fun i m => by rw [spb.eq];exact Finmap.mem_union.mpr (.inl (next i m)))
  refine ⟨{b with heap := updField b.heap (guardTarget pivot lo) 9 (.ptr e)},?_,spb.poke next _ _,same⟩
  rw [repoint,Step.exec,Step.exec,Option.bind_some]
  change (Step.seq ..).exec a = _
  rw [Step.exec,one,Option.bind_some]
  exact two

theorem retarget_keys : (retarget h lo pivot hi w e).keys = h.keys := by
  simp [retarget]

end DCH.Unified.Merger.SpineFront
