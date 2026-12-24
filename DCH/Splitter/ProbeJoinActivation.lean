module

public import DCH.Splitter.ProbeJoinScan
import Mathlib.Tactic

/-! Initialize from four endpoint links on the original blocks. The scalar ceiling in activateBracket is used by the proof of the bound only. The runtime branch reads just the three lengths. -/
@[expose] public section
noncomputable section
namespace DCH.OracleArray.ProbeTree.Junction
open Merger ProtectedSearch TreeSplitter
open scoped Classical


open Replay Overlay Historical
variable {ι : Type} {n a h : ℕ} {col next : ProtectedColoring n}
  {row : ℕ → ι} {t : Tape ι} {test : ι → Bool × Bool}

structure Input (ι : Type) where
  first : ι
  last : ι
  left : ι
  right : ι

def front (row : ℕ → ι) (n a h : ℕ) : Input ι :=
  ⟨row 0,row n,row a,row (h+1)⟩

def startAt (t : Tape ι) (p : Input ι) (n a h : ℕ) : Cursor × Tips ι × ℕ :=
  if h-a≤min a (n-h) then
    (.narrow a h,configure t p.left (t.prev p.right) (.narrow a h))
  else (Replay.start n,configure t p.first p.last (Replay.start n))

theorem init (ok : t.Maps n row) (guard : Valid col a h) :
    let c := atPos (activateBracket guard)
    startAt t (front row n a h) n a h=(c,tips row c,entryFee c) := by
  let s := activateBracket guard
  have execute := configure_eq ok (atPos s) (bracket s).ordered (bracket s).bounded (positive s)
  unfold s at execute
  unfold activateBracket at execute ⊢
  dsimp only at execute ⊢
  split
  · rename_i hle
    rw [startAt,ite_eq_left hle,front]
    dsimp only
    rw [(ok _ guard.bounded).2]
    simp only [dite_eq_left hle] at execute
    exact congrArg (Prod.mk (Cursor.narrow a h)) execute
  · rename_i hle
    rw [startAt,ite_eq_right hle]
    simp only [dite_eq_right hle] at execute
    exact congrArg (Prod.mk (Replay.start n)) execute

inductive First (t : Tape ι) (test : ι → Bool × Bool) (n a h : ℕ) (input : Input ι) :
    Reply ι → ℕ → Prop
  | issue {out k} (run : Run t test (startAt t input n a h).1 (startAt t input n a h).2.1 out k) :
      First t test n a h input out (16+(startAt t input n a h).2.2+k)

theorem first (ok : t.Maps n row) (bits : Marks n row test next)
    (guard : Valid col a h) (hm : col.Shrinks next) (f : Oracle next) :
    let out := ((activateBracket guard).shrink hm).query f
    ∃k,First t test n a h (front row n a h) (observed row out.reply) k ∧
      retained a h out.reply ∧ k+charged a h out.reply ≤ 64*(h-a)+28+44*out.rounds := by
  obtain ⟨valid_,fund⟩ := begin_join guard
  obtain ⟨k,run,ready,paid⟩ := resume_run ok bits guard _ valid_ hm f
  refine ⟨_,.issue (k:=k) ?_,ready,?_⟩
  · rw [init ok guard];exact run
  · rw [init ok guard];dsimp only;omega

variable {xs : List ℝ} {j : SplitterJoin.Closed xs}

theorem cast_first (size : n=xs.length) (ok : t.Maps n row) (bits : Marks n row test next)
    (hm : (searchCast size (Closed.joined j).colors (cursorOf (.joined j))).1.Shrinks next)
    (f : Oracle next) :
    let s := (searchCast size (Closed.joined j).colors (cursorOf (.joined j))).2
    let out := (s.shrink hm).query f
    ∃k,First t test n j.blocks.left.size j.stop
          (front row n j.blocks.left.size j.stop) (observed row out.reply) k ∧
      retained j.blocks.left.size j.stop out.reply ∧
      k+charged j.blocks.left.size j.stop out.reply ≤ 64*j.blocks.fresh.length+28+44*out.rounds := by
  subst n
  have eq := first ok bits j.valid.bracket hm f
  rw [show j.stop-j.blocks.left.size=j.blocks.fresh.length by rw [j.stop_ok];omega] at eq
  exact eq

end DCH.OracleArray.ProbeTree.Junction
