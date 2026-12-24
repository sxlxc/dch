module
public import DCH.Unified.Merger.PhysMergerFinal.Fixed.Script
public import DCH.Unified.Merger.PhysMergerFinal.Fixed.Live
import Mathlib.Tactic

/-! Test both orientations, then check the two current owners. The
checks read the six lower registers and preserve the upper half. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Start
open PointerMachine HeapFrame DCH.Merger
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open TieBookWrapper (Heap Name)
open PerturbCmp PhysMergerStep Overlay Filter ColumnRay MergerBands TwoPhaseEngine
open scoped Classical

namespace Fixed.Meter
open TieBookWrapper (Row)
open SymbolicApply (TaggedPointRow)
open FingerTree24Mut (Step)
open DCH.Unified.JoinDelete (optPtr ifEq ifEq_true ifEq_false)
variable {s t u : Splitter.Mem} {line : Line} {a b : Loc} {data : Data} {sd : Bool}
  {x y : Bool} {k : Cut} {vs : List Loc}

def turns (east : Bool) : Shadow.Code :=
  Check.guard east (Check.checkAt 4) (Check.guard (!east) (Check.checkAt 5) (Shadow.output true))

private theorem orientation {u : Shadow.State} {i : Shadow.Slot} (v : Shadow.Has u i a.point)
    (left : Shadow.Has u 2 line.a.point) (right : Shadow.Has u 3 line.b.point) :
    Shadow.Returns (Check.checkAt i) u (!DisjointCoreTwoPhase.Scan.side line a) := by
  have input : Shadow.Loaded ![2,3,i] u ![line.a.point,line.b.point,a.point] := by
    intro j;fin_cases j <;> first | exact left | exact right | exact v
  have eq : (!DisjointCoreTwoPhase.Scan.side line a) =
      Shadow.accepts true (decidePred polyOrient ![line.a.point,line.b.point,a.point]) := by
    unfold DisjointCoreTwoPhase.Scan.side SymbolicApply.strictlyAbove rayLine
    dsimp only
    cases decidePred polyOrient ![line.a.point,line.b.point,a.point] <;> rfl
  rw [eq]
  exact Shadow.check_exec polyOrient input true

def Kept (s t : Splitter.Mem) :=
  t.heap = s.heap ∧ ∀ i : Fin 32, 16 ≤ i.val → t.reg i = s.reg i

theorem Kept.trans (fst : Kept s t) (snd : Kept t u) : Kept s u :=
  ⟨snd.1.trans fst.1,fun i h => (snd.2 i h).trans (fst.2 i h)⟩

structure Args (s : Splitter.Mem) (line : Line) (a b : Loc) : Prop where
  zero : s.reg 19 = .nil
  rayL : s.reg 21 = .ptr line.a.cache
  rayR : s.reg 22 = .ptr line.b.cache
  west : s.reg 23 = .ptr a.cache
  east : s.reg 26 = .ptr b.cache
  bypassL : s.reg 27 = optPtr a.shortcut
  bypassR : s.reg 28 = optPtr b.shortcut
  left : TaggedPointRow s.heap line.a.cache line.a.point
  right : TaggedPointRow s.heap line.b.cache line.b.point
  first : TaggedPointRow s.heap a.cache a.point
  last : TaggedPointRow s.heap b.cache b.point

theorem Args.keep (h : Args s line a b) (k : Kept s t) : Args t line a b := by
  refine ⟨(k.2 _ (by decide)).trans h.zero,(k.2 _ (by decide)).trans h.rayL,
    (k.2 _ (by decide)).trans h.rayR,(k.2 _ (by decide)).trans h.west,
    (k.2 _ (by decide)).trans h.east,(k.2 _ (by decide)).trans h.bypassL,
    (k.2 _ (by decide)).trans h.bypassR,?_,?_,?_,?_⟩
  all_goals rw [k.1]; first | exact h.left | exact h.right | exact h.first | exact h.last

def prep : Splitter.Micro := .seqList [
  .copy 21 2,.copy 22 3,.copy 23 4,.copy 26 5]

def packed (s : Splitter.Mem) (line : Line) (a b : Loc) :=
  (((s.put 2 (.ptr line.a.cache)).put 3 (.ptr line.b.cache)).put
    4 (.ptr a.cache)).put 5 (.ptr b.cache)

def Loaded (s : Splitter.Mem) (line : Line) (a b : Loc) :=
  Shadow.Has (base16 s) 2 line.a.point ∧ Shadow.Has (base16 s) 3 line.b.point ∧
  Shadow.Has (base16 s) 4 a.point ∧ Shadow.Has (base16 s) 5 b.point

theorem pack (h : Args s line a b) :
    (prep.toRoutine 31).Runs s (packed s line a b) 7 s.size ∧
      Kept s (packed s line a b) ∧ Loaded (packed s line a b) line a b := by
  have ev : prep.exec s = some (packed s line a b) := by
    simp +decide [prep,Step.seqList,Step.exec,packed,Store.put,h.rayL,h.rayR,h.west,h.east]
  obtain ⟨_,lk,fl⟩ := h.left
  obtain ⟨_,rk,fr⟩ := h.right
  obtain ⟨_,ak,fa⟩ := h.first
  obtain ⟨_,bk,fb⟩ := h.last
  refine ⟨(Step.sound _ _ ev).1,⟨rfl,?_⟩,⟨_,_,rfl,lk,fl⟩,⟨_,_,rfl,rk,fr⟩,
    ⟨_,_,rfl,ak,fa⟩,⟨_,_,rfl,bk,fb⟩⟩
  intro i hi
  simp (disch:=omega) [packed,Store.put,Function.update_of_ne]

def initial (east : Bool) := Routine.seq 31 (prep.toRoutine 31) (checkCode (turns east))
def fee (east : Bool) := 8 + (turns east).cost

theorem initial_runs (east : Bool) (h : Args s line a b) :
    ∃ t, (initial east).Runs s t (fee east) s.size ∧ Kept s t ∧
      t.reg 14 = Shadow.bit (Transition east line a b) := by
  obtain ⟨run,keep,left,right,west,east_⟩ := pack h
  have res : Shadow.Returns (turns east) (base16 (packed s line a b)) (Transition east line a b) := by
    have e : Transition east line a b =
        (((!DisjointCoreTwoPhase.Scan.side line a) == east) &&
        (((!DisjointCoreTwoPhase.Scan.side line b) == !east) && true)) := by
      unfold Transition
      cases east <;> cases DisjointCoreTwoPhase.Scan.side line a <;>
        cases DisjointCoreTwoPhase.Scan.side line b <;> rfl
    rw [e]
    apply Check.guard_exec east (orientation west left right)
    intro t k
    apply Check.guard_exec (!east)
      (orientation (east_.move k) (left.move k) (right.move k))
    exact fun _ _ => Shadow.output_exec _ _
  obtain ⟨t,go,heap,bit,ks⟩ := check_runs res
  exact ⟨t,(Routine.seq_runs 31 run go).mono le_rfl (max_le le_rfl le_rfl),
    keep.trans ⟨heap,ks⟩,bit⟩

end Fixed.Meter
end DCH.Unified.Merger.PhysMergerFinal.Start
