module

public import DCH.Splitter.ProbeJoinProbe
public import DCH.Splitter.ProbeJoinBank
import Mathlib.Tactic

/-! Execute the deterministic protected query on a joined strip. Suspensions retain the exact pointer quadruple. There is no traversal until the first invocation, and no reinitialization on later shrinks. -/
@[expose] public section
noncomputable section
namespace DCH.OracleArray.ProbeTree.Junction
open Merger ProtectedSearch TreeSplitter
open scoped Classical


open Replay
variable {ι : Type} {n a h : ℕ} {col next : ProtectedColoring n}
  {row : ℕ → ι} {t : Tape ι} {test : ι → Bool × Bool}

inductive Reply (ι : Type)
  | found (u : ι)
  | pause (s : Cursor) (saved : Tips ι)

inductive Run (t : Tape ι) (test : ι → Bool × Bool) :
    Cursor → Tips ι → Reply ι → ℕ → Prop
  | hit {s x item} (seen : inspect t test x s=.hit item) : Run t test s x (.found item) 32
  | stop {s x} (seen : inspect t test x s=.stop) : Run t test s x (.pause s x) 32
  | step {s x c l r output k}
      (seen : inspect t test x s=.more c l r)
      (tail : Run t test c (configure t l r c).1 output k) :
      Run t test s x output (32+(configure t l r c).2+k)

def observed (row : ℕ → ι) : OracleArray.State.Reply col → Reply ι
  | .split i _ => .found (row i)
  | .pause s _ => .pause (atPos s) (tips row (atPos s))

def charged (a h : ℕ) : OracleArray.State.Reply col → ℕ
  | .split .. => 0
  | .pause s _ => limit n a h (atPos s)

def retained (a h : ℕ) : OracleArray.State.Reply col → Prop
  | .split .. => True
  | .pause s _ => valid n a h (atPos s)

theorem bracket (s : State col) : Valid col (fringe (atPos s)).1 (fringe (atPos s)).2 := by
  cases s <;> assumption

theorem positive (s : State col) (l r z : ℕ) (eq : atPos s=.grow l r z) : 0 < z := by
  cases s with
  | narrow => contradiction
  | grow lo hi stride k ok pow left =>
    simp only [atPos,Cursor.grow.injEq] at eq
    omega

theorem scan (ok : t.Maps n row) (bits : Marks n row test col)
    (guard : Valid col a h) (f : Oracle col) (s : State col) (good : valid n a h (atPos s)) :
    let out := s.query f
    ∃k,Run t test (atPos s) (tips row (atPos s)) (observed row out.reply) k ∧
      retained a h out.reply ∧
      k+charged a h out.reply ≤ limit n a h (atPos s)+44*out.rounds := by
  have seen := inspect_eq ok bits (atPos s) (bracket s) (positive s)
  have exact_ := exact_step s f
  rw [←exact_] at seen
  rw [OracleArray.State.query]
  split
  · rename_i i hit bound eq
    rw [eq] at seen
    exact ⟨_,.hit seen,trivial,by rw [charged];dsimp only;omega⟩
  · rename_i cover eq
    rw [eq] at seen
    exact ⟨_,.stop seen,good,by dsimp only [charged];omega⟩
  · rename_i next inc short eq
    rw [eq] at seen exact_
    obtain ⟨stored_,pay⟩ := advance guard good (bracket s)
      (show Replay.step col.inspect (atPos s)=.next (atPos next) from exact_.symm)
    obtain ⟨k,run,ready,paid⟩ := scan ok bits guard f next stored_
    have eqs := configure_eq ok (atPos next) (bracket next).ordered (bracket next).bounded (positive next)
    refine ⟨_,.step (k:=k) (show inspect t test _ _=.more (atPos next)
      (row (fringe (atPos next)).1) (row (fringe (atPos next)).2) from seen) ?_,ready,?_⟩
    · rw [eqs];exact run
    · rw [eqs];dsimp only;omega
termination_by s.width

theorem resume_run (ok : t.Maps n row) (bits : Marks n row test next)
    (guard : Valid col a h) (s : State col) (good : valid n a h (atPos s))
    (hm : col.Shrinks next) (f : Oracle next) :
    let out := (s.shrink hm).query f
    ∃k,Run t test (atPos s) (tips row (atPos s)) (observed row out.reply) k ∧
      retained a h out.reply ∧
      k+charged a h out.reply ≤ limit n a h (atPos s)+44*out.rounds := by
  have before : valid n a h (atPos (s.shrink hm)) := by rw [shrink];exact good
  simpa only [shrink] using scan ok bits (guard.shrinks hm) f _ before

end DCH.OracleArray.ProbeTree.Junction
