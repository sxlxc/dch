module

public import DCH.Splitter.ProbeDispatch
public import DCH.Splitter.ProbeDigits
import Mathlib.Tactic

/-! Deterministic tie resolution by the two actual leaf callbacks. The first search uses the protected splitter rounds. Replaying the old and new tests requires only comparisons on linked separator leaves and the two retained ends. -/
@[expose] public section
namespace DCH.OracleArray.ProbeTree
open ProtectedSearch

variable {α : Type} {n : ℕ} {c d : ProtectedColoring n}


namespace Interval
open FingerTree
variable {ι : Type} {t : Links ι ℕ} {L : Layout t}


variable {w : Span L} {col later : ProtectedColoring w.size} {test a b : ι → Bool × Bool}

def frame (ports : Ports L) (e : Ends w) (test : ι → Bool × Bool) (k : ℕ) : Bits × ℕ :=
  let red := probeCaps ports e test Prod.fst k
  let blue := probeCaps ports e test (fun x => !x.2) k
  ((fun j => (red.read k j,!(blue.read k j))),red.work+blue.work)

theorem frame_eq (keys : Ranked L) (ports : Ports L) (e : Ends w)
    (ready : Local w col test) (k : ℕ) :
    frame ports e test k=snapshot e (w.pad col).inspect k := by
  unfold frame
  rw [probe_caps keys ports e ready,probe_caps keys ports e ready]
  rfl

def pass (ports : Ports L) (e : Ends w) (a b : ι → Bool × Bool)
    (k : ℕ) : Option ℕ × ℕ :=
  let old := frame ports e a k
  let next := frame ports e b k
  (Replay.trial old.1 next.1 k (.old (Replay.start w.size)),old.2+next.2+32*k+8)

def resolve (ports : Ports L) (e : Ends w) (a b : ι → Bool × Bool) :
    ℕ → ℕ → Option ℕ × ℕ
  | 0,_ => (none,0)
  | fuel+1,k =>
    let z := pass ports e a b k
    match z.1 with
    | some i => (some i,z.2)
    | none =>
      let next := resolve ports e a b fuel (2*k)
      (next.1,z.2+next.2)

theorem resolve_eq (keys : Ranked L) (ports : Ports L) (e : Ends w)
    (before : Local w col a) (after : Local w later b) (fuel k : ℕ) :
    resolve ports e a b fuel k=
      retry e (w.pad col).inspect (w.pad later).inspect fuel k := by
  induction fuel generalizing k with
  | zero => rfl
  | succ fuel ih =>
    rw [resolve,retry]
    simp only [pass,frame_eq keys ports e before,frame_eq keys ports e after,attempt,ih]
    cases Replay.trial (snapshot e (w.pad col).inspect k).1
      (snapshot e (w.pad later).inspect k).1 k (.old (Replay.start w.size)) <;> rfl

def pointed (ports : Ports L) (s : Closed w col) (hm : col.Shrinks later)
    (a b : ι → Bool × Bool) : Outcome w later × ℕ :=
  let scan := run (s.position.shrink (Span.pad_changes hm))
  match scan.reply with
  | .pause next _ => (.pause ⟨s.ends,next⟩,scan.rounds)
  | .found _ _ =>
    let res := resolve ports s.ends a b (2*w.size+8) 1
    match res.1 with
    | none => (.invalid,scan.rounds+res.2)
    | some j =>
      let leaf := find t (w.base+j-1) L.rootHeight s.ends.first s.ends.last
      (.split leaf.1,scan.rounds+res.2+leaf.2+3)

theorem pointed_eq (keys : Ranked L) (ports : Ports L) (s : Closed w col)
    (hm : col.Shrinks later) (before : Local w col a) (after : Local w later b) :
    pointed ports s hm a b=select s hm (w.pad col).inspect (w.pad later).inspect := by
  unfold pointed
  simp only [resolve_eq keys ports s.ends before after]
  rfl

end Interval
end DCH.OracleArray.ProbeTree
