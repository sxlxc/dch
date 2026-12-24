module

public import DCH.Merger.Machine.ScanPivotDynamicDelta
public import DCH.Merger.Machine.ReplaceDirectCandidateRead
import Mathlib.Tactic

/-! Reconstruct the two old rows from the deleted point and the two outer flanks supplied by the source program. Saved probe colors can then be evaluated using only the current heap and these two rows. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace.Direct.Junction
open OracleArray Overlay Historical
open scoped Classical


namespace Gaps
open CandidateWindow PointerMachine FingerTree.Code SourceSplice BridgeCode Cslib.Algorithms.Lean

structure Corrections where
  before : ℕ
  after : ℕ
  left : Row
  right : Row

def Corrections.load (c : Corrections) :=
  delta c.before c.after c.left c.right

def recover (m : Mem) (p : Point) : TimeM ℕ (Option Corrections) := do
  TimeM.tick 34
  let .ptr u := m.reg 7 | return none
  let .ptr v := m.reg 8 | return none
  let some (a,l) := CandidateRead.flank m.heap (m.reg 7) 8 | return none
  let some (b,r) := CandidateRead.flank m.heap (m.reg 8) 1 | return none
  return some ⟨u,v,raw l a (some p),raw (some p) b r⟩

theorem recovered {m : Mem} {root : ℕ} {pre fresh tail : List Cell} {a b : Cell}
    (thread : Thread m.heap root (pre++(a::fresh)++b::tail))
    (left : m.reg 7=.ptr a.addr) (right : m.reg 8=.ptr b.addr) (p : Point) :
    (recover m p).ret=some ⟨a.addr,b.addr,raw (pre.map Cell.point).getLast? a.point (some p),
      raw (some p) b.point (tail.map Cell.point).head?⟩ ∧ (recover m p).time=34 := by
  have predecessor := Position.fromThread (pre:=pre) (a:=a) (post:=fresh++b::tail)
    (by rw [List.append_assoc] at thread;exact thread)
  have successor := Position.fromThread (pre:=pre++a::fresh) (a:=b) (post:=tail) thread
  have first : CandidateRead.flank m.heap (.ptr a.addr) 8=some (a.point,pre.getLast?.map Cell.point) :=
    CandidateRead.flank_eq predecessor.own predecessor.before predecessor.pred
  have last : CandidateRead.flank m.heap (.ptr b.addr) 1=some (b.point,tail.head?.map Cell.point) :=
    CandidateRead.flank_eq successor.own successor.after_ successor.succ
  simp [recover,left,right,first,last]

end Gaps

end DCH.Merger.Physical.PaperReplace.Direct.Junction
