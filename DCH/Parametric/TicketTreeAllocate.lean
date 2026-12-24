module

public import DCH.Parametric.TicketTreeFind
public import DCH.Machine.RegisterBank
import Mathlib.Tactic

/-! Load the directory payload from the exact coordinates and serial counters.
Save its address in the protected output bank before rebalancing. -/
@[expose] public section
noncomputable section
namespace DCH.Parametric.Outer.Catalog.TicketTree
open PointerMachine Columns.TreeMachine Merger.Physical.BridgeCode Kinetic
open Cslib.Algorithms.Lean RBTree
open scoped Classical


abbrev Work := Store (16+3) 4
abbrev Program := Routine (16+3) 4

def sources : Fin 4 → Fin 16 := ![6,13,8,14]
def allocate : Program := (MakeRecord.make 5 sources).bank 3

theorem allocate_runs {d b p} (s : Work) (arg : Input s.base b d p) :
    ∃ u, allocate.Runs s u 10 (s.size+1) ∧ Input u.base b d p ∧
      u.reg 5=.ptr (MakeRecord.fresh s.heap) ∧
      u.heap=s.heap.insert (MakeRecord.fresh s.heap) (encode (toLex p,b.next)) := by
  have op := MakeRecord.make_runs s.base 5 sources (by intro i;fin_cases i <;> decide)
  have full := (MakeRecord.make 5 sources).bank_runs s.extra op
  rw [Store.extend_base] at full
  have eq : s.base.reg ∘ sources=encode (toLex p,b.next) := by
    funext i
    fin_cases i
    · exact arg.coord.1
    · exact arg.coord.2
    · exact arg.id
    · exact arg.power
  refine ⟨_,full,?_,?_,?_⟩
  · rw [Store.base_extend]
    exact ⟨arg.rt,arg.coord,arg.id,arg.power⟩
  · change (Store.extend _ _).reg (Fin.castAdd 3 (5 : Fin 16))=_
    simp only [Store.extend,Fin.addCases_left,MakeRecord.made,Function.update_self,Store.base]
  · change s.heap.insert _ (s.base.reg ∘ sources)=_
    rw [eq];rfl

def counters (s : Work) (i : ℕ) (w : Word) := s.reg 16=.scalar i ∧
  s.reg 17=.scalar (Perturb.serialExponent 3 i) ∧ s.reg 18=w

def save (new_ : Bool) : Script (16+3) 4 :=
  if new_ then ops [.assignment (.copy 5 18),.assignment (.constant 1 11),
    .assignment (.arithmetic .add 8 11 16),.assignment (.constant 3 11),
    .assignment (.arithmetic .mul 14 11 17)]
  else ops [.assignment (.copy 5 18),.assignment (.copy 8 16),.assignment (.copy 14 17)]

theorem save_runs {d b p} (s : Work) (arg : Input s.base b d p) (fresh : Bool) :
    ∃ u, ((save fresh).code 0).Runs s u 10 s.size ∧ Input u.base b d p ∧
      u.heap=s.heap ∧ u.reg 5=s.reg 5 ∧ counters u (if fresh then b.next+1 else b.next) (s.reg 5) := by
  have id_ : s.reg 8=.scalar b.next := arg.id
  have ex : s.reg 14=.scalar (Perturb.serialExponent 3 b.next) := arg.power

  cases fresh with
  | false =>
    let u := ((s.put 18 (s.reg 5)).put 16 (s.reg 8)).put 17 (s.reg 14)
    have ev : (save false).exec s=some u := rfl
    exact ⟨u,((save false).sound 0 ev).1.mono (by decide) le_rfl,
      ⟨arg.rt,arg.coord,arg.id,arg.power⟩,rfl,rfl,id_,ex,rfl⟩
  | true =>
    let u := ((((s.put 18 (s.reg 5)).put 11 (.scalar 1)).put 16 (.scalar (b.next+1))).put
      11 (.scalar 3)).put 17 (.scalar (3*(Perturb.serialExponent 3 b.next : ℝ)))
    have ev : (save true).exec s=some u := by
      simp [save,ops,Script.exec,Atom.exec,Assignment.eval,Arithmetic.eval,Store.put,id_,ex,u,
        mul_comm]
    refine ⟨u,((save true).sound 0 ev).1,⟨arg.rt,arg.coord,arg.id,arg.power⟩,rfl,rfl,?_,?_,rfl⟩
    · change Word.scalar ((b.next : ℝ)+1)=Word.scalar (↑(b.next+1 : ℕ))
      simp
    · change Word.scalar (3*(Perturb.serialExponent 3 b.next : ℝ))=Word.scalar (Perturb.serialExponent 3 (b.next+1))
      simp [mul_comm]

end DCH.Parametric.Outer.Catalog.TicketTree
