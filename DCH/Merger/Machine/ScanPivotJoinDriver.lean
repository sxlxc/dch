module

public import DCH.Merger.Machine.ScanPivotJoinCompare
import Mathlib.Tactic

/-! The linked search loop reads from a retained cache, follows neighboring pointers and saves the exact returned physical cursor. Each pass runs one costed color dispatch, followed by positioning if a new probe is needed. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace.Direct.Junction
open PointerMachine FingerTree.Code SourceSplice SharedHandle SharedHandle.Creation BridgeCode
open OracleArray OracleArray.ProbeTree.Junction Overlay Historical
open scoped Classical


namespace Driver
open ProbeTree ProbeTree.Replay Cslib.Algorithms.Lean

inductive Result where
  | found (u : Ptr)
  | pause (s : State)

def answer : ProbeTree.Junction.Reply Ptr → Result
  | .found u => .found u
  | .pause c hold => .pause (packed c hold)

inductive Loop (h : Storage) (t : Tape Ptr) (r b : Option Point) : State → Result → ℕ → Prop
  | found {s u} (exam : (advance h t r b s).ret=.hit u) :
      Loop h t r b s (.found u) ((advance h t r b s).time+2)
  | pause {s} (exam : (advance h t r b s).ret=.stop) :
      Loop h t r b s (.pause s) ((advance h t r b s).time+2)
  | move {s c x y out k} (exam : (advance h t r b s).ret=.more c x y)
      (tail : Loop h t r b (prepare t x y c).ret out k) :
      Loop h t r b s out ((advance h t r b s).time+2+(prepare t x y c).time+k)

variable {h : Storage} {t : Tape Ptr} {r b : Option Point}
  {c : Cursor} {p : Tips Ptr} {out : ProbeTree.Junction.Reply Ptr} {k n a u : ℕ}

theorem loop (run : Run t (evaluate h r b) c p out k) :
    ∃i,Loop h t r b (packed c p) (answer out) i ∧ i≤32*k := by
  induction run with
  | @hit c p item seen =>
    obtain ⟨eq,le⟩ := advance_eq h t r b c p
    exact ⟨_,.found (eq.trans seen),by omega⟩
  | @stop c p seen =>
    obtain ⟨eq,le⟩ := advance_eq h t r b c p
    exact ⟨_,.pause (eq.trans seen),by omega⟩
  | @step c p new x y output j seen _ ih =>
    obtain ⟨eq,le⟩ := advance_eq h t r b c p
    obtain ⟨same,fee⟩ := prepare_eq t x y new
    obtain ⟨i,tail,cost⟩ := ih
    rw [←same] at tail
    exact ⟨_,.move (eq.trans seen) tail,by omega⟩

def first (t : Tape Ptr) (p : ProbeTree.Junction.Input Ptr) (n a u : ℕ) : TimeM ℕ State := do
  TimeM.tick 20
  if u-a≤min a (n-u) then prepare t p.left (t.prev p.right) (.narrow a u)
  else prepare t p.first p.last (Replay.start n)

theorem first_eq (t : Tape Ptr) (p : ProbeTree.Junction.Input Ptr) (n a u : ℕ) :
    let z := startAt t p n a u
    (first t p n a u).ret=packed z.1 z.2.1 ∧ (first t p n a u).time≤32*(16+z.2.2) := by
  simp only [first,startAt,TimeM.ret_bind,TimeM.time_bind,TimeM.time_tick]
  split
  · obtain ⟨eq,le⟩ := prepare_eq t p.left (t.prev p.right) (.narrow a u)
    exact ⟨eq,by dsimp only;omega⟩
  · obtain ⟨eq,le⟩ := prepare_eq t p.first p.last (Replay.start n)
    exact ⟨eq,by dsimp only;omega⟩

inductive Handle where
  | new (n a u : ℕ) (hdr : Header)
  | held (first last : Option ℕ) (s : State)

def encode : Cache → Handle
  | .new n a u hdr => .new n a u hdr
  | .paused x y c p => .held x y (packed c p)

def Execute (h : Storage) (r b : Option Point) (out : Result) (k : ℕ) : Handle → Prop
  | .new n a u hdr =>
    let t := tape h hdr.first hdr.last
    let init := first t hdr.input n a u
    ∃i,Loop h t r b init.ret out i ∧ k=init.time+i
  | .held x y s => Loop h (tape h x y) r b s out k

theorem run {cache : Cache} (exec : Cache.Exec h r b out k cache) :
    ∃i,Execute h r b (answer out) i (encode cache) ∧ i≤32*k := by
  cases cache with
  | paused => exact loop exec
  | new n a u hdr =>
    cases exec with
    | issue run =>
      obtain ⟨i,tail,cost⟩ := loop run
      obtain ⟨same,fee⟩ := first_eq (tape h hdr.first hdr.last) hdr.input n a u
      rw [←same] at tail
      exact ⟨_,⟨i,tail,rfl⟩,by omega⟩

end Driver

end DCH.Merger.Physical.PaperReplace.Direct.Junction
