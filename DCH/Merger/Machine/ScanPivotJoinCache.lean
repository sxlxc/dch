module

public import DCH.Merger.Machine.ScanPivotJoinFingers
import Mathlib.Tactic

/-! Transport the retained pointers through a rebasing of one numeric slot. Neither absolute ranks in the source nor the identity of the candidate table are fields of the runtime cursor. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace.Direct.Junction
open PointerMachine FingerTree.Code SourceSplice SharedHandle SharedHandle.Creation BridgeCode
open OracleArray OracleArray.ProbeTree.Junction Overlay Historical
open scoped Classical


open ProbeTree ProbeTree.Replay ProtectedSearch TreeSplitter

variable {S T : Finset Point} {s : PayloadState S} {t : PayloadState T}
  {a b : ℕ} {xs : List ℕ} {start : Bool}

def good (a b : ℕ) (start : Bool) : SearchToken → Prop
  | .numeric n c u =>
    if start then ∃h : Valid c a b,u=activateBracket h
    else Valid c a b ∧ valid n a b (atPos u)
  | .gap .. => False

def balance (a b : ℕ) (start : Bool) : SearchToken → ℕ
  | .numeric n _ u => if start then 64*(b-a)+28 else limit n a b (atPos u)
  | .gap .. => 0

inductive Cache where
  | new (n a b : ℕ) (header : Header)
  | paused (first last : Option ℕ) (cursor : Cursor) (held : Tips Ptr)

def mount (xs : List ℕ) (a b : ℕ) (start : Bool) : SearchToken → Cache
  | .numeric n _ u =>
    if start then .new n a b ⟨xs.head?,xs.getLast?,(xs.take a).getLast?,(xs.drop b).head?⟩
    else .paused xs.head? xs.getLast? (atPos u) (tips (row xs) (atPos u))
  | .gap .. => .new 0 0 0 ⟨none,none,none,none⟩

def Cache.Exec (heap : Storage) (red blue : Option Point)
    (out : ProbeTree.Junction.Reply Ptr) (k : ℕ) : Cache → Prop
  | .new n a b h =>
    First (tape heap h.first h.last) (evaluate heap red blue) n a b h.input out k
  | .paused x y cursor held => Run (tape heap x y) (evaluate heap red blue) cursor held out k

theorem transported (eq : numericToken s=numericToken t) (h : Prepared s a b start)
    (xs : List ℕ) :
    Prepared t a b start ∧ opening s a b start=opening t a b start ∧
      mount xs a b start (numericToken s)=mount xs a b start (numericToken t) := by
  have p : good a b start (numericToken s) := by cases start <;> exact h
  rw [eq] at p
  refine ⟨by cases start <;> exact p,?_,by rw [eq]⟩
  exact congrArg (balance a b start) eq

variable {heap : Storage} {loc : Point → ℕ} {out : ProbeTree.Junction.Reply Ptr}
  {k : ℕ} {red blue : Option Point}

theorem execute (win : Window heap loc s.rows xs) (h : Prepared s a b start)
    (run : Steps heap xs s red blue a b start out k) :
    Cache.Exec heap red blue out k (mount xs a b start (numericToken s)) := by
  cases start with
  | false => exact run
  | true =>
    let hdr : Header := ⟨xs.head?,xs.getLast?,(xs.take a).getLast?,(xs.drop b).head?⟩
    have same : hdr.Matches xs a b := ⟨rfl,rfl,rfl,rfl⟩
    have le := h.carried.1.ordered.trans h.carried.1.bounded
    have input := (Header.correct (heap:=heap) same (by rw [win.length];exact le)).1
    rw [win.length] at input
    change First (source heap xs) (evaluate heap red blue) s.rows.size a b hdr.input out k
    rw [input]
    exact run

end DCH.Merger.Physical.PaperReplace.Direct.Junction
