module

public import DCH.Merger.Machine.Fragment
import Mathlib.Tactic

/-! Iterate a finite instruction body on the common register file. Each
comparison and each return edge consumes a pointer-machine instruction. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.Fragment
open PointerMachine FingerTree.Code FingerTree.Code.Flow FingerTree.Code.Link

def repeatCode (P : Fragment) (r zero : Fin 10) : Bytecode (2+P.length) :=
  Fin.addCases (fun i => if i=0 then .equal r zero (left P.length 1) (right 2 P.first) else .halt)
    (fun i => match P.code i with
      | .halt => .equal r r (left P.length 0) (left P.length 0)
      | op => rename (right 2) op)

theorem guard_code (P : Fragment) (r z : Fin 10) (i : Fin 2) :
    repeatCode P r z (left P.length i)=(if i=0 then .equal r z (left P.length 1) (right 2 P.first) else .halt) := by
  simp [repeatCode,left]

theorem body_code (P : Fragment) (r z : Fin 10) (i : Fin P.length) :
    repeatCode P r z (right 2 i)=match P.code i with
      | .halt => .equal r r (left P.length 0) (left P.length 0)
      | op => rename (right 2) op := by simp [repeatCode,right]

def repeatUntil (P : Fragment) (r z : Fin 10) : Fragment := ⟨_,repeatCode P r z,left _ 0,left _ 1,by rw [guard_code]; rfl⟩

abbrev loopAt (P : Fragment) (r z : Fin 10) (pc : Fin (2+P.length)) (m : Memory) : (withCode (repeatCode P r z)).State :=
  ⟨pc,m.regs,m.heap⟩

theorem empty (P : Fragment) (r z : Fin 10) (m : Memory) (eq : m.regs r=m.regs z) :
    (P.repeatUntil r z).Runs m m 1 m.heap.keys.card := by
  let s := loopAt P r z (left _ 0) m
  let t := loopAt P r z (left _ 1) m
  have run : (withCode (repeatCode P r z)).step s=some t := by
    simp [s,t,loopAt,PointerMachine.step,withCode,guard_code,eq]
  exact (Trace.step run (Trace.refl t)).weaken (by decide) (by simp [s,t])

theorem again (P : Fragment) (r z : Fin 10) {m n t : Memory} {k l p q : ℕ}
    (ne : m.regs r≠m.regs z) (body : P.Runs m n k p) (tail : (P.repeatUntil r z).Runs n t l q) :
    (P.repeatUntil r z).Runs m t (1+k+1+l) (max (max (max m.heap.keys.card p) n.heap.keys.card) q) := by
  let s := loopAt P r z (left _ 0) m
  let u := loopAt P r z (right 2 P.first) m
  let v := loopAt P r z (right 2 P.last) n
  let w := loopAt P r z (left _ 0) n
  have enter_ : (withCode (repeatCode P r z)).step s=some u := by simp [s,u,loopAt,PointerMachine.step,withCode,guard_code,ne]
  have exit_ : (withCode (repeatCode P r z)).step v=some w := by simp [v,w,loopAt,PointerMachine.step,withCode,body_code,P.halt]
  have middle := lift_trace (repeatCode P r z) (right 2) (a:=P.code) (fun i active => by
    rw [body_code];cases eq : P.code i <;> simp_all) body
  have first := Trace.step enter_ (Trace.refl u)
  have last := Trace.step exit_ (Trace.refl w)
  have done_ := ((first.then_ middle).then_ last).then_ tail
  exact done_.weaken (by omega) (by simp [s,u,v,w])

end DCH.Merger.Physical.Fragment
