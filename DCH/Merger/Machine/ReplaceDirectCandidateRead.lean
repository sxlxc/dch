module

public import DCH.Merger.Machine.ReverseCrossRead
public import DCH.Merger.CandidateEdit
import Mathlib.Tactic

/-! Local update of the candidate rows from the two source registers.
The exterior slopes are recovered from the live source thread. No
search in the old table or absolute array index is an argument. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace.Direct.CandidateRead
open PointerMachine FingerTree.Code SourceSplice BridgeCode EqualityIndex Cslib.Algorithms.Lean
open CandidateWindow

/-- Each flank needs one register, a neighbor link, at most two
three-field payload reads, a nil test, three arithmetic operations
for the slope and a link to the new interval. The terminal case uses
the same allowance. -/
def flank (h : Storage) (port : Word) (link : Fin 9) : Option (Point × Option Point) := do
  let .ptr i := port | none
  let a ← payloadAt h i
  let q ← read h i link
  match q with
  | .nil => return (a,none)
  | .ptr j => return (a,some (← payloadAt h j))
  | _ => none

/-- Read the two outer edges. The inner edges are overwritten by
`fill`, including when the replacement packet is empty. -/
def issue (m : Mem) (L : List Point) : TimeM ℕ (Option (List CandidateWindow.Row)) := do
  TimeM.tick 13
  let some (a,prev) := flank m.heap (m.reg 7) 8 | return none
  TimeM.tick 13
  let some (b,next) := flank m.heap (m.reg 8) 1 | return none
  let found ← fill (raw prev a none) (raw none b next) L
  return some found

theorem flank_eq {h : Storage} {c : Cell} {f : Fin 9} {outer : Option Cell}
    (live : HasPayload h c) (edge : read h c.addr f=some (word outer))
    (others : ∀q∈outer,HasPayload h q) :
    flank h (.ptr c.addr) f=some (c.point,outer.map Cell.point) := by
  cases outer with
  | none => simp [flank,payload_at live,edge,word]
  | some q => simp [flank,payload_at live,edge,word,payload_at (others q rfl)]

variable {m : Mem} {root : ℕ} {pre middle tail : List Cell} {a b : Cell} {L : List Point}

theorem issue_eq
    (th : Thread m.heap root (pre++(a::middle)++b::tail))
    (left : m.reg 7=.ptr a.addr) (right : m.reg 8=.ptr b.addr) :
    (issue m L).ret=some (rows (pre.map Cell.point).getLast? (tail.map Cell.point).head?
      (a.point::L++[b.point])) ∧ (issue m L).time=22*L.length+56 := by
  have lp := Position.fromThread (pre:=pre) (a:=a) (post:=middle++b::tail)
    (by rw [List.append_assoc] at th; exact th)
  have rp := Position.fromThread (pre:=pre++a::middle) (a:=b) (post:=tail) th
  have lo : flank m.heap (.ptr a.addr) 8=some (a.point,pre.getLast?.map Cell.point) :=
    flank_eq lp.own lp.before lp.pred
  have hi : flank m.heap (.ptr b.addr) 1=some (b.point,tail.head?.map Cell.point) :=
    flank_eq rp.own rp.after_ rp.succ
  obtain ⟨result,cost⟩ := fill_run (pre.getLast?.map Cell.point) (tail.head?.map Cell.point)
    none none a.point b.point L
  simp only [issue,left,right,lo,hi,TimeM.ret_bind,TimeM.time_bind,TimeM.time_tick,TimeM.ret_pure,
    TimeM.time_pure,List.getLast?_map,List.head?_map,result,cost]
  exact ⟨trivial,by omega⟩

end DCH.Merger.Physical.PaperReplace.Direct.CandidateRead
