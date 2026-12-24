module

public import DCH.Merger.Machine.ScanPivotNativeHostMirrorCoreRetraceIssue
import Mathlib.Tactic

/-! The physical repeat loop implements Replay.execute on arbitrary cursor, flags and fuel. Once a hit is found, remaining iterations perform only a mode check and decrement. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace.ClippedLookup.Bands
open PointerMachine FingerTree.Code BridgeCode SourceSplice Overlay ApplyShortcuts SpliceView SharedHandle SharedHandle.Alignment SharedHandle.Creation
open scoped Classical

namespace Retrace
open Direct.Junction

open OracleArray OracleArray.ProbeTree.Junction
variable {X : Finset Point} {sl : Slice (SiteInput X)} {loc : Point → ℕ}
variable {xs : List ℕ} {h : Storage} {a : Ptr}

open OracleArray.ProbeTree
variable {red blue : Option Point}

open Dynamic ProtectedSearch Replay

variable {a b c d : Bank} {x y : ℝ} {n k m j lo hi u z : ℕ}
variable {P Q : Routine R F} {i l : Slot}

variable {first : Bool} {read prev now : Bits}

variable {cur : Replay.Cursor} {st : Mode} {flags : Option (List ℕ)} {acc : List ℕ}

def clocked (a : Bank) (x : ℝ) := Function.update a 0 x

theorem Views.clock (h : Views a k prev now) (x : ℝ) : Views (clocked a x) k prev now := by
  refine ⟨⟨h.units.zero,h.units.one,h.units.half⟩,h.side,fun j => ?_,fun j => ?_⟩
  · exact h.old j
  exact h.current j

theorem Flags.clock (e : Flags a flags) (x : ℝ) : Flags (clocked a x) flags := by
  cases flags with
  | none => exact e
  | some acc => obtain ⟨yes,u,high,digits⟩ := e;exact ⟨yes,u,high,digits⟩

theorem Active.clock (v : Active a first cur flags) (x : ℝ) : Active (clocked a x) first cur flags := by
  refine ⟨v.1,?_,v.2.2.clock x⟩
  cases cur <;> exact ⟨v.2.1.1,v.2.1.2.1,v.2.1.2.2⟩

theorem Current.clock (v : Current a flags st) (x : ℝ) : Current (clocked a x) flags st := by
  cases st with
  | old cur => exact Active.clock (first:=true) v x
  | new cur => exact Active.clock (first:=false) v x
  | done _ => exact ⟨v.1,v.2⟩

def Answer (a : Bank) : Option ℕ → Prop
  | none => a 17≤1
  | some j => a 17=2 ∧ a 18=j

def tickClock := ar .sub 0 12 0
def engine := repeated 11 0 (.seq 5 round tickClock.prog)

theorem executed (input : Views a k prev now) (v : Current a flags st) (val : a 0=j) :
    let ans := Replay.execute prev now (powers (k+1)) j st flags
    ∃b,RealRun engine a b (20*ans.2+6*j+1) ∧ Answer b ans.1 ∧ b 10=a 10 := by
  induction j generalizing a flags st with
  | zero =>
    have done_ : ¬a 11<a 0 := by rw [input.units.zero,val,Nat.cast_zero];exact lt_irrefl _
    refine ⟨a,(ended _ done_).more (by omega),?_,rfl⟩
    cases st with
    | old _ => change a 17≤1;rw [v.1];norm_num [bit]
    | new _ => change a 17≤1;rw [v.1];norm_num [bit]
    | done _ => exact v
  | succ j ih =>
    have yes : a 11<a 0 := by rw [input.units.zero,val];positivity
    obtain ⟨b,run,e,current⟩ := issue_runs input v
    have at_ : tickClock.act b 0=j := by
      change b 0-b 12=_
      rw [e 0 (by decide),e 12 (by decide),input.units.one,val,Nat.cast_add,Nat.cast_one]
      ring
    have next : Current (tickClock.act b) _ _ := current.clock (b 0-b 12)
    have data : Views (tickClock.act b) k prev now := (input.keep e).clock (b 0-b 12)
    obtain ⟨u,more,out,depth⟩ := ih data next at_
    rw [Replay.execute]
    have cost : tickClock.cost=1 := rfl
    exact ⟨u,((run.seq (tickClock.runs b)).step more yes).more (by dsimp only;omega),
      out,depth.trans (e 10 (by decide))⟩

/-- The starting bank holds the slice length in slot 0 and the depth in 10. -/
def reset := mv 0 15 ▷ₛ mv 10 0 ▷ₛ lit 14 0 ▷ₛ lit 16 1 ▷ₛ lit 17 0 ▷ₛ lit 19 0
def runTrial := Routine.seq 5 reset.prog engine

theorem execution (input : Views a k prev now) (size : a 0=n) (depth : a 10=k) :
    let ans := Replay.execute prev now (powers (k+1)) k (.old (Replay.start n)) none
    ∃b,RealRun runTrial a b (20*ans.2+6*k+13) ∧ Answer b ans.1 ∧ b 10=k := by
  have v : Current (reset.act a) none (.old (Replay.start n)) :=
    ⟨by simp [reset,chain,lit,mv,bit],⟨Nat.cast_zero.symm,size,Nat.cast_one.symm⟩,rfl⟩
  have seed : Views (reset.act a) k prev now := by
    refine ⟨⟨input.units.zero,input.units.one,input.units.half⟩,input.side,fun j => ?_,fun j => ?_⟩
    · exact input.old j
    exact input.current j
  obtain ⟨b,run,out,count⟩ := executed seed v (show reset.act a 0=(k:ℝ) from depth)
  have cost : reset.cost=11 := rfl
  exact ⟨b,((reset.runs a).seq run).more (by omega),out,count.trans depth⟩

end Retrace

end DCH.Merger.Physical.PaperReplace.ClippedLookup.Bands
