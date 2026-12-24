module

public import DCH.Merger.Machine.ScanPivotJoinMove
import Mathlib.Tactic

/-! Heap reads in a probe round. A real candidate reads both neighboring payloads at the same per-flank rate as CandidateRead.issue. Two adjacent candidates determine one test. The growth case may need the second test. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace.Direct.Junction
open PointerMachine FingerTree.Code SourceSplice SharedHandle SharedHandle.Creation BridgeCode
open OracleArray OracleArray.ProbeTree.Junction Overlay Historical
open scoped Classical


namespace Driver
open ProbeTree ProbeTree.Replay Cslib.Algorithms.Lean

def paint (heap : Storage) (red blue : Option Point) (x : Ptr) : TimeM ℕ (Bool × Bool) := do
  TimeM.tick 2
  match x with
  | .start => return (true,false)
  | .high => return (false,true)
  | .cell i =>
    TimeM.tick 13
    TimeM.tick 13
    TimeM.tick 24
    return evaluate heap red blue (.cell i)

theorem paint_eq (h : Storage) (r b : Option Point) (x : Ptr) :
    (paint h r b x).ret=evaluate h r b x ∧ (paint h r b x).time≤52 := by
  cases x <;> exact ⟨rfl,by simp [paint]⟩

def pair (h : Storage) (t : Tape Ptr) (r b : Option Point) (x : Ptr) :
    TimeM ℕ (Decision Ptr) := do
  TimeM.tick 16
  let y := t.next x
  let a ← paint h r b x
  let c ← paint h r b y
  return if a=(false,false) then .found x
    else if c=(false,false) then .found y
    else if a.1 && c.2 then .pause
    else if a.1 then .right else .left

theorem pair_eq (h : Storage) (t : Tape Ptr) (r b : Option Point) (x : Ptr) :
    (pair h t r b x).ret=testPair (evaluate h r b) (x,t.next x) ∧ (pair h t r b x).time≤120 := by
  simp only [pair,TimeM.ret_bind,TimeM.time_bind,TimeM.time_tick,TimeM.ret_pure,TimeM.time_pure,
    (paint_eq ..).1]
  have := (paint_eq h r b x).2
  have := (paint_eq h r b (t.next x)).2
  exact ⟨rfl,by omega⟩

def advance (h : Storage) (t : Tape Ptr) (r b : Option Point) (s : State) : TimeM ℕ (Move Ptr) := do
  TimeM.tick 32
  let a ← pair h t r b s.ports.first
  match s.cursor with
  | .narrow l u =>
    return match a with
    | .found x => .hit x
    | .pause => .stop
    | .left => .more (.narrow l (s.index-1)) s.ports.low (t.prev s.ports.first)
    | .right => .more (.narrow (s.index+1) u) (t.next s.ports.first) s.ports.high
  | .grow l u z =>
    match a with
    | .found x => return .hit x
    | .pause => return .stop
    | .left => return .more (.narrow l (up l u z-1)) s.ports.low (t.prev s.ports.first)
    | .right =>
      let c ← pair h t r b s.ports.second
      return match c with
      | .found x => .hit x
      | .pause => .stop
      | .left => .more (.grow (up l u z+1) (down l u z-1) (2*z))
          (t.next s.ports.first) (t.prev s.ports.second)
      | .right => .more (.narrow (down l u z+1) u) (t.next s.ports.second) s.ports.high

theorem advance_eq (h : Storage) (t : Tape Ptr) (r b : Option Point) (c : Cursor) (p : Tips Ptr) :
    (advance h t r b (packed c p)).ret=inspect t (evaluate h r b) p c ∧
      (advance h t r b (packed c p)).time≤272 := by
  have first_ := (pair_eq h t r b p.first).2
  have second_ := (pair_eq h t r b p.second).2
  cases c <;> simp only [advance,packed,TimeM.ret_bind,TimeM.time_bind,TimeM.time_tick,
    TimeM.ret_pure,TimeM.time_pure,(pair_eq ..).1,inspect]
  · cases testPair (evaluate h r b) (p.first,t.next p.first) <;>
      simp only [TimeM.ret_bind,TimeM.time_bind,TimeM.ret_pure,TimeM.time_pure,(pair_eq ..).1] <;>
      refine ⟨?_,by omega⟩
    all_goals first | trivial | cases testPair (evaluate h r b) (p.second,t.next p.second) <;> rfl
  · cases testPair (evaluate h r b) (p.first,t.next p.first) <;> exact ⟨rfl,by omega⟩

end Driver

end DCH.Merger.Physical.PaperReplace.Direct.Junction
