module

public import DCH.Merger.Program
import Mathlib.Tactic

/-! A finite bytecode fragment for the upper-chain turn test. A caller places
the six input coordinates in registers 0–5. Registers 6–9 are scratch
registers. The last comparison branches to one of two halting labels. -/

@[expose] public section

namespace DCH.Merger

open PointerMachine

abbrev turnMachine : PointerMachine where
  registers := 10
  fields := 0
  labels := 9
  code := fun i => match i.val with
    | 0 => .arithmetic .sub 5 3 6 1
    | 1 => .arithmetic .sub 2 0 7 2
    | 2 => .arithmetic .mul 6 7 8 3
    | 3 => .arithmetic .sub 3 1 6 4
    | 4 => .arithmetic .sub 4 2 7 5
    | 5 => .arithmetic .mul 6 7 9 6
    | 6 => .less 8 9 7 8
    | _ => .halt

def turnStart (p q r : Point) (heap : Finmap (fun _ : ℕ => turnMachine.Record)) :
    turnMachine.State where
  pc := 0
  heap := heap
  reg := fun i => match i.val with
    | 0 => .scalar p.1
    | 1 => .scalar p.2
    | 2 => .scalar q.1
    | 3 => .scalar q.2
    | 4 => .scalar r.1
    | 5 => .scalar r.2
    | _ => .nil

def writeTmp (s : turnMachine.State) (dst : Fin turnMachine.registers)
    (value : ℝ) (label : Fin turnMachine.labels) : turnMachine.State :=
  {s with pc := label, reg := Function.update s.reg dst (.scalar value)}

/-- Actual instruction count for the orientation test used at each scan step. -/
theorem turnMachine_correct (p q r : Point) (heap : Finmap (fun _ : ℕ => turnMachine.Record)) :
    ∃ last, ∃ run : turnMachine.Call (turnStart p q r heap) last,
      run.time = 7 ∧ (last.pc = 7 ↔ Scan.strictTurn p q r) ∧
      (∀ s ∈ run.states, s.heap = heap) := by
  classical
  let a := turnStart p q r heap
  let b := writeTmp a 6 (r.2-q.2) 1
  let c := writeTmp b 7 (q.1-p.1) 2
  let d := writeTmp c 8 ((r.2-q.2)*(q.1-p.1)) 3
  let e := writeTmp d 6 (q.2-p.2) 4
  let f := writeTmp e 7 (r.1-q.1) 5
  let g := writeTmp f 9 ((q.2-p.2)*(r.1-q.1)) 6
  let label : Fin turnMachine.labels := if Scan.strictTurn p q r then 7 else 8
  let z : turnMachine.State := {g with pc := label}
  have ha : turnMachine.step a = some b := by
    simp [PointerMachine.step,a,b,writeTmp,turnMachine,turnStart,Arithmetic.eval]
  have hb : turnMachine.step b = some c := by
    simp [PointerMachine.step,a,b,c,writeTmp,turnMachine,turnStart,Arithmetic.eval,Function.update]
  have hc : turnMachine.step c = some d := by
    simp [PointerMachine.step,a,b,c,d,writeTmp,turnMachine,turnStart,Arithmetic.eval,Function.update]
  have hd : turnMachine.step d = some e := by
    simp [PointerMachine.step,a,b,c,d,e,writeTmp,turnMachine,turnStart,Arithmetic.eval,Function.update]
  have he : turnMachine.step e = some f := by
    simp [PointerMachine.step,a,b,c,d,e,f,writeTmp,turnMachine,turnStart,Arithmetic.eval,Function.update]
  have hf : turnMachine.step f = some g := by
    simp [PointerMachine.step,a,b,c,d,e,f,g,writeTmp,turnMachine,turnStart,Arithmetic.eval,Function.update]
  have hg : turnMachine.step g = some z := by
    simp [PointerMachine.step,a,b,c,d,e,f,g,z,label,writeTmp,turnMachine,turnStart,
      Function.update,Scan.strictTurn]
  let run : turnMachine.Call a z :=
    ⟨[0,1,2,3,4,5,6],[a,b,c,d,e,f,g,z],
     .stepL ⟨rfl,ha⟩ (.stepL ⟨rfl,hb⟩ (.stepL ⟨rfl,hc⟩
     (.stepL ⟨rfl,hd⟩ (.stepL ⟨rfl,he⟩ (.stepL ⟨rfl,hf⟩ (.stepL ⟨rfl,hg⟩ (.refl z))))))),
     by by_cases h : Scan.strictTurn p q r <;> simp [z,label,h,turnMachine]⟩
  refine ⟨z,run,rfl,?_,?_⟩
  · by_cases h : Scan.strictTurn p q r <;> simp [z,label,h]
  · intro s hs
    simp only [run,List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl

end DCH.Merger
