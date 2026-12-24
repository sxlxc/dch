module
public import DCH.Unified.Merger.PerturbCmp
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCore.Shadow
open PointerMachine DCH.Merger.Physical.BridgeCode PerturbCmp
open scoped Classical

abbrev Code := Script 16 10
abbrev State := Store 16 10
abbrev Slot := Fin 6
def arg (i : Slot) : Fin 16 := Fin.castAdd 10 i
def read (i : Slot) (j : Fin 10) (d : Fin 16) : Code := load (arg i) j d
def literal (n : ℝ) (d : Fin 16) : Code := .atom (.assignment (.constant n d))
def arithmetic (op : Arithmetic) (a b c : Fin 16) : Code := assign (.arithmetic op a b c)

structure Stable (s t : State) : Prop where
  heap : t.heap = s.heap
  args : ∀ i, t.reg (arg i) = s.reg (arg i)

variable {s t u : State}
theorem Stable.refl (s : State) : Stable s s := ⟨rfl,fun _ => rfl⟩
theorem Stable.trans (a : Stable s t) (b : Stable t u) : Stable s u :=
  ⟨b.heap.trans a.heap,fun i => (b.args i).trans (a.args i)⟩
theorem Stable.put (h : Stable s t) (d : Fin 16) (w : Word) (n : 6 ≤ d.val) :
    Stable s (t.put d w) := by
  refine ⟨h.heap,fun i => (Function.update_of_ne ?_ ..).trans (h.args i)⟩
  intro e
  have eq : i.val = d.val := congrArg Fin.val e
  omega

def Has (s : State) (i : Slot) (p : TaggedPoint) :=
  ∃ a r, s.reg (arg i) = .ptr a ∧ s.heap.lookup a = some r ∧
    r 0 = .scalar p.pt.1 ∧ r 1 = .scalar p.pt.2 ∧ r 2 = .scalar p.tag.code

theorem Has.move {i p} (a : Has s i p) (h : Stable s t) : Has t i p := by
  unfold Has;rw [h.heap,h.args];exact a

def extract (i : Slot) (tag : Tag) (j : Fin 13) : Code :=
  if tag.isFinite && j == 0 then read i 0 8
  else if tag.isFinite && j == 1 then read i 1 8
  else literal (unpackVec ⟨(0,0),tag⟩ j) 8

theorem extract_exec {i p} (h : Has s i p) (j : Fin 13) :
    (extract i p.tag j).exec s = some (s.put 8 (.scalar (unpackVec p j))) := by
  obtain ⟨a,r,ptr,lk,x,y,_⟩ := h
  by_cases hj : j = 0
  · subst j
    cases e : p.tag.isFinite <;>
      simp [extract,read,load,Script.exec,Atom.exec,literal,Assignment.eval,
        unpackVec,e,ptr,lk,x]
  by_cases hk : j = 1
  · subst j
    cases e : p.tag.isFinite <;>
      simp [extract,read,load,Script.exec,Atom.exec,literal,Assignment.eval,
        unpackVec,e,ptr,lk,y]
  have a : j.val ≠ 0 := fun e => hj (Fin.ext e)
  have b : j.val ≠ 1 := fun e => hk (Fin.ext e)
  simp [extract,hj,hk,literal,Script.exec,Atom.exec,Assignment.eval,unpackVec,a,b]

def dispatch (i : Slot) (j : Fin 13) : List Tag → Code
  | [] => .skip
  | a::xs => .seq (literal a.code 7) (.branch (.equal 6 7) (extract i a j) (dispatch i j xs))

theorem dispatch_exec {i p} (h : Has s i p) (tag : s.reg 6 = .scalar p.tag.code)
    (j : Fin 13) (xs : List Tag) (m : p.tag ∈ xs) :
    (dispatch i j xs).exec s = some ((s.put 7 (.scalar p.tag.code)).put 8 (.scalar (unpackVec p j))) := by
  induction xs generalizing s with
  | nil => contradiction
  | cons a xs ih =>
    let v := s.put 7 (.scalar a.code)
    have ok := h.move ((Stable.refl s).put 7 (.scalar a.code) (by decide))
    have test : (Comparison.equal 6 7).target v = some (decide (p.tag = a)) := by
      simp +decide [Comparison.target,v,Store.put,tag,Tag.code_injective.eq_iff]
    change ((some v).bind (Script.exec (.branch (.equal 6 7) _ _))) = _
    rw [Option.bind_some,Script.exec,test,Option.bind_some]
    by_cases eq : p.tag = a
    · subst a;simpa [v] using extract_exec ok j
    simp only [decide_eq_true_eq,eq,↓reduceIte]
    simpa [v,Store.put] using ih ok tag ((List.mem_cons.mp m).resolve_left eq)

def variableCode (i : Slot) (j : Fin 13) : Code :=
  .seq (read i 2 6) (dispatch i j Finset.univ.toList)

theorem variable_exec {i p} (h : Has s i p) (j : Fin 13) :
    ∃ t, (variableCode i j).exec s = some t ∧ Stable s t ∧
      t.reg 8 = .scalar (unpackVec p j) ∧ t.reg 9 = s.reg 9 ∧ t.reg 10 = s.reg 10 := by
  obtain ⟨a,r,ptr,lk,_,_,tag⟩ := id h
  have keep := (Stable.refl s).put 6 (.scalar p.tag.code) (by decide)
  have e := dispatch_exec (h.move keep) (by simp [Store.put]) j Finset.univ.toList (by simp)
  refine ⟨_,?_,(keep.put 7 (.scalar p.tag.code) (by decide)).put 8
    (.scalar (unpackVec p j)) (by decide),rfl,rfl,rfl⟩
  simpa [variableCode,Script.exec,read,load,Atom.exec,ptr,lk,tag] using e

end DCH.Unified.Merger.DisjointCore.Shadow
