module
public import DCH.Unified.Merger.PhysMergerFinal.Fixed.Decision
import Mathlib.Tactic

/-! The six inputs to a single pair test are the new consecutive pair,
the two endpoints of the fixed ray, and its old one- or two-point hit. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Start
open PointerMachine HeapFrame DCH.Merger
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open TieBookWrapper (Heap Name)
open PerturbCmp PhysMergerStep Overlay Filter ColumnRay MergerBands TwoPhaseEngine
open scoped Classical

namespace Fixed.Check
open Physical.BridgeCode (Script)
open DisjointCore.Shadow

variable {s : Shadow.State} {a b w : Loc} {line : Line}

def guard (want : Bool) (query next : Shadow.Code) : Shadow.Code :=
  .seq query (.seq (.atom (.assignment (.clear 11))) (.branch (.equal 14 11)
    (if want then output false else next) (if want then next else output false)))

theorem guard_exec (want : Bool) {query next : Shadow.Code} {x y : Bool}
    (first : Returns query s x) (second : ∀ t, Stable s t → Returns next t y) :
    Returns (guard want query next) s ((x == want) && y) := by
  obtain ⟨t,go,k,out⟩ := first
  let u := t.put 11 .nil
  have keep : Stable s u := k.put 11 _ (by decide)
  have nil : u.reg 11 = .nil := rfl
  have reg : u.reg 14 = bit x := out
  unfold Returns
  rw [guard,Script.exec,go,Option.bind_some,Script.exec,
    show (Script.atom (.assignment (.clear 11)) : Shadow.Code).exec t = some u from rfl,Option.bind_some]
  obtain ⟨v,yes,ky,oy⟩ := second u keep
  obtain ⟨z,no,kn,on_⟩ := output_exec u false
  cases x <;> cases want
  · exact ⟨v,by simp [Script.exec,Comparison.target,reg,bit,nil,yes],keep.trans ky,oy⟩
  · exact ⟨z,by simp [Script.exec,Comparison.target,reg,bit,nil,no],keep.trans kn,on_⟩
  · exact ⟨z,by simp [Script.exec,Comparison.target,reg,bit,nil,no],keep.trans kn,on_⟩
  exact ⟨v,by simp [Script.exec,Comparison.target,reg,bit,nil,yes],keep.trans ky,oy⟩

def against : Shadow.Code :=
  .seq (.atom (.assignment (.clear 11))) (.branch (.equal 5 11)
    (sideTest false true) (sideTest false false))

structure Args (s : Shadow.State) (line : Line) (a b : Loc) : Prop where
  left : Has s 0 a.point
  right : Has s 1 b.point
  west : Has s 2 line.a.point
  east : Has s 3 line.b.point
  old : ∃ u ∈ line.hitA, Has s 4 u.point
  tail : Holds s 5 (line.hitB.map Loc.point)

theorem Args.move {t : Shadow.State} (h : Args s line a b) (k : Stable s t) :
    Args t line a b := by
  obtain ⟨u,m,q⟩ := h.old
  exact ⟨h.left.move k,h.right.move k,h.west.move k,h.east.move k,
    ⟨u,m,q.move k⟩,h.tail.move k⟩

theorem against_exec (input : Args s line a b) :
    Returns against s (beyondBit line a b) := by
  let u := s.put 11 .nil
  have k : Stable s u := (Stable.refl s).put 11 _ (by decide)
  have nil : u.reg 11 = .nil := rfl
  obtain ⟨hl,hr,ha,hb,⟨d,m,hd⟩,he⟩ := input.move k
  obtain ⟨t,go,keep,out⟩ := side_exec (high:=false) hl hr ha hb hd he
  rw [beyondBit,show line.hitA = some d from m,Option.any_some]
  refine ⟨t,?_,k.trans keep,out⟩
  rw [against,Script.exec,show (Script.atom (.assignment (.clear 11)) : Shadow.Code).exec s =
    some u from rfl,Option.bind_some]
  cases e : line.hitB.map Loc.point with
  | none =>
    rw [e] at he go
    have off : u.reg 5 = .nil := he
    simpa [Script.exec,Comparison.target,nil,off] using go
  | some w =>
    rw [e] at he go
    have on_ : u.reg 5 ≠ .nil := Has.nonempty he
    simpa [Script.exec,Comparison.target,nil,on_] using go

def checkAt (i : Shadow.Slot) := Shadow.check polyOrient ![2,3,i] true
def script (east : Bool) : Shadow.Code :=
  guard east (checkAt 0) (guard (!east) (checkAt 1) against)

private theorem at_exec {i : Shadow.Slot} (v : Has s i w.point) (left : Has s 2 line.a.point)
    (right : Has s 3 line.b.point) :
    Returns (checkAt i) s (!DisjointCoreTwoPhase.Scan.side line w) := by
  have h : Shadow.Loaded ![2,3,i] s ![line.a.point,line.b.point,w.point] := by
    intro j;fin_cases j <;> first | exact left | exact right | exact v
  have eq : (!DisjointCoreTwoPhase.Scan.side line w) =
      accepts true (decidePred polyOrient ![line.a.point,line.b.point,w.point]) := by
    unfold DisjointCoreTwoPhase.Scan.side SymbolicApply.strictlyAbove rayLine
    dsimp only
    cases decidePred polyOrient ![line.a.point,line.b.point,w.point] <;> rfl
  rw [eq]
  exact check_exec polyOrient h true

theorem script_exec (east : Bool) (input : Args s line a b) :
    Returns (script east) s (accept east line a b) := by
  have e : accept east line a b =
      (((!DisjointCoreTwoPhase.Scan.side line a) == east) &&
      (((!DisjointCoreTwoPhase.Scan.side line b) == !east) && beyondBit line a b)) := by
    unfold accept
    cases east <;> cases DisjointCoreTwoPhase.Scan.side line a <;>
      cases DisjointCoreTwoPhase.Scan.side line b <;> rfl
  rw [e]
  apply guard_exec east (at_exec input.left input.west input.east)
  intro t k
  have h := input.move k
  apply guard_exec (!east) (at_exec h.right h.west h.east)
  exact fun _ ks => against_exec (h.move ks)

end Fixed.Check
end DCH.Unified.Merger.PhysMergerFinal.Start
