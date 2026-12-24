module
public import DCH.Unified.Merger.Splitter.ProbePowers
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.Splitter
open PointerMachine FingerTree FingerTree.Code.Flow FingerTree24 FingerTree24Mut
open scoped Classical
open OracleArray.ProbeTree ProtectedSearch
namespace Scalar

open Replay
/-- The first eight scalar ports hold zero, one, the trial budget, the
size, and the two pairs of red/blue cutoffs. -/
structure Input {n : ℕ} (c d : ProtectedColoring n) (k : ℕ) (v : Regs) : Prop where
  zero : v 0 = 0
  one : v 1 = 1
  budget : v 2 = k
  size : v 3 = n
  red : v 4 = c.redEnd.val
  blue : v 5 = c.beforeBlue.val
  red' : v 6 = d.redEnd.val
  blue' : v 7 = d.beforeBlue.val

variable {n k : ℕ} {c d : ProtectedColoring n} {v u : Regs}

theorem Input.keep (a : Input c d k v) (same : Same 8 v u) : Input c d k u :=
  ⟨(same 0 (by decide)).trans a.zero,(same 1 (by decide)).trans a.one,
    (same 2 (by decide)).trans a.budget,(same 3 (by decide)).trans a.size,
    (same 4 (by decide)).trans a.red,(same 5 (by decide)).trans a.blue,
    (same 6 (by decide)).trans a.red',(same 7 (by decide)).trans a.blue'⟩

def AtCursor (v : Regs) : Cursor → Prop
  | .grow l h z => v 10 = l ∧ v 11 = h ∧ v 12 = z
  | .narrow l h => v 10 = l ∧ v 11 = h ∧ v 12 = 0

def AtMode (v : Regs) : Mode → Prop
  | .old s => v 14 = 0 ∧ v 13 = 0 ∧ AtCursor v s
  | .new s => v 14 = 0 ∧ v 13 = 1 ∧ AtCursor v s
  | .done i => v 14 = 1 ∧ v 15 = i

def After (v u : Regs) (s : Cursor) : Choice → Prop
  | .found i => u 14 = 1 ∧ u 15 = i ∧ u 23 = 1
  | .pause => u 14 = v 14 ∧ u 13 = 1 ∧ AtCursor u s ∧ u 23 = 1
  | .next t => u 14 = v 14 ∧ u 13 = v 13 ∧ AtCursor u t ∧ u 23 = 0

def readColor (c : ProtectedColoring n) (v : Regs) (red blue : Idx) :=
  v red = c.redEnd.val ∧ v blue = c.beforeBlue.val

def foundAt (j : Idx) (succ : Bool) := ops [.set 14 1,
  if succ then .add j 1 15 else .copy j 15,.set 23 1]

def suspend := ops [.set 13 1,.set 23 1]

def inspectAt (red blue j : Idx) (left right : Block) : Block :=
  .lt red j (.lt blue j left (foundAt j false))
    (.lt j blue (.eq red j (foundAt j true) right) suspend)

def finish (v : Regs) (left right : Block) : Action → Regs
  | .found i => Function.update (Function.update (Function.update v 14 1) 15 i) 23 1
  | .suspend => suspend.eval v
  | .left => left.eval v
  | .right => right.eval v

theorem action_eq (c : ProtectedColoring n) (j : ℕ) :
    probe c.inspect j =
      if c.redEnd.val < j then (if c.beforeBlue.val < j then .left else .found j)
      else if j < c.beforeBlue.val then (if c.redEnd.val = j then .found (j+1) else .right)
      else .suspend := by
  simp only [probe,ProtectedColoring.inspect,Prod.mk.injEq,decide_eq_true_eq,
    decide_eq_false_iff_not,Bool.and_eq_true]
  split_ifs <;> first | rfl | omega

theorem inspect_eval {red blue j : Idx} (a : readColor c v red blue)
    (one : v 1 = 1) (ne : j ≠ 14) (l r : Block) :
    (inspectAt red blue j l r).eval v = finish v l r (probe c.inspect (v j)) := by
  rw [action_eq]
  simp only [inspectAt,Block.eval,a.1,a.2]
  split_ifs <;> simp +decide [foundAt,finish,ops,Block.eval,Function.update_of_ne ne,one]

def firstIndex := ops [.add 10 12 20,.sub 20 1 20,.lt 11 20 (.copy 11 20) .skip]
def secondIndex := ops [.add 11 1 21,.sub 21 12 21,.add 20 1 22,.lt 21 22 (.copy 22 21) .skip]
def leftEdge := ops [.sub 20 1 11,.set 12 0,.set 23 0]
def rightEdge (j : Idx) := ops [.add j 1 10,.set 12 0,.set 23 0]
def middle := ops [.add 20 1 10,.sub 21 1 11,.add 12 12 12,.set 23 0]

def grow (red blue : Idx) := Block.seq firstIndex
  (inspectAt red blue 20 leftEdge (.seq secondIndex (inspectAt red blue 21 middle (rightEdge 21))))

def midIndex := ops [.add 19 19 20,.sub 11 10 21,.add 21 1 21,
  .lt 20 21 (.copy 19 20) (.sub 19 1 20),.add 10 20 20]
def bisect (red blue : Idx) := Block.seq midIndex (inspectAt red blue 20 leftEdge (rightEdge 20))

theorem first_eval (v : Regs) (one : v 1 = 1) :
    firstIndex.eval v = Function.update v 20 (min (v 11) (v 10+v 12-1)) := by
  simp +decide [firstIndex,ops,Block.eval,one]
  split <;> rename_i e
  · simp [min_eq_left (by omega : v 11 ≤ v 10+v 12-1)]
  · simp [min_eq_right (by omega : v 10+v 12-1 ≤ v 11)]

theorem second_eval (v : Regs) (one : v 1 = 1) :
    secondIndex.eval v = Function.update (Function.update (Function.update v 21 (v 11+1-v 12))
      22 (v 20+1)) 21 (max (v 20+1) (v 11+1-v 12)) := by
  simp +decide [secondIndex,ops,Block.eval,one]
  split <;> rename_i e
  · rw [max_eq_left (by omega)]
  · rw [max_eq_right (by omega)]
    ext i
    by_cases h : i = 21
    · subst i; simp +decide
    · simp [Function.update_of_ne h]

theorem mid_eval (v : Regs) (one : v 1 = 1) :
    let w := v 11-v 10+1
    let q := if w ≤ 2*v 19 then v 19-1 else v 19
    midIndex.eval v = Function.update (Function.update (Function.update v 20 (2*v 19)) 21 w)
      20 (v 10+q) := by
  by_cases e : v 19+v 19 ≤ v 11-v 10
  · simp +decide [midIndex,ops,Block.eval,one,two_mul,e,not_lt.mpr e]
  · simp +decide [midIndex,ops,Block.eval,one,two_mul,e,lt_of_not_ge e]

def Stable (v u : Regs) := Same 10 v u ∧ u 19 = v 19

theorem stable_upd {i : Idx} {m : ℕ} (a : Stable v u) (lo : 10 ≤ i.val) (ne : i ≠ 19) :
    Stable v (Function.update u i m) := by
  refine ⟨fun j h => ?_,by rw [Function.update_of_ne ne.symm,a.2]⟩
  rw [Function.update_of_ne (show j ≠ i from fun e => by subst j;omega),a.1 _ h]

theorem readColor.upd {red blue i : Idx} {m : ℕ}
    (a : readColor c v red blue) (r : red.val < 8) (b : blue.val < 8)
    (hi : 8 ≤ i.val) : readColor c (Function.update v i m) red blue := by
  have nr : red ≠ i := fun e => by subst red;omega
  have nb : blue ≠ i := fun e => by subst blue;omega
  simpa [readColor,Function.update_of_ne nr,Function.update_of_ne nb] using a

set_option maxHeartbeats 800000 in
theorem grow_correct {red blue : Idx} {l h z : ℕ}
    (col : readColor c v red blue) (r : red.val < 8) (b : blue.val < 8)
    (one : v 1 = 1) (pos : AtCursor v (.grow l h z)) :
    let u := (grow red blue).eval v
    Stable v u ∧ After v u (.grow l h z) (Replay.step c.inspect (.grow l h z)) := by
  obtain ⟨hl,hh,hz⟩ := pos
  subst l h z
  let j := min (v 11) (v 10+v 12-1)
  let a := Function.update v 20 j
  have ca : readColor c a red blue := col.upd r b (by decide)
  have oa : a 1 = 1 := by simp +decide [a,one]
  have ja : a 20 = j := by simp [a]
  change Stable v _ ∧ _
  unfold grow
  rw [Block.eval,first_eval v one,inspect_eval ca oa (by decide),ja,Replay.step]
  cases e : probe c.inspect j with
  | right =>
    let t := max (j+1) (v 11+1-v 12)
    let y := Function.update (Function.update (Function.update a 21 (v 11+1-v 12)) 22 (j+1)) 21 t
    have cy : readColor c y red blue :=
      ((ca.upd r b (by decide)).upd r b (by decide)).upd r b (by decide)
    have oy : y 1 = 1 := by simp +decide [y,oa]
    have ty : y 21 = t := by simp [y]
    have yy : secondIndex.eval a = y := by
      rw [second_eval a oa,ja];simp +decide [y,t,a]
    dsimp only [finish]
    rw [Block.eval,yy,inspect_eval cy oy (by decide),ty]
    cases et : probe c.inspect t <;>
      simp +decide [finish,middle,rightEdge,suspend,ops,Block.eval,y,a,j,t,
        After,AtCursor,one,two_mul] <;>
      repeat' first | apply stable_upd | decide | exact ⟨fun _ _ => rfl,rfl⟩
  | _ =>
    simp +decide [finish,leftEdge,suspend,ops,Block.eval,a,j,After,AtCursor,one];
      repeat' first | apply stable_upd | decide | exact ⟨fun _ _ => rfl,rfl⟩

set_option maxHeartbeats 600000 in
theorem bisect_correct {red blue : Idx} {l h : ℕ} {tail : NumList}
    (col : readColor c v red blue) (r : red.val < 8) (b : blue.val < 8)
    (one : v 1 = 1) (pos : AtCursor v (.narrow l h)) :
    let u := (bisect red blue).eval v
    let out := Replay.narrow c.inspect l h (v 19::tail)
    Stable v u ∧ After v u (.narrow l h) out.1 ∧
      out.2 = some (if u 23 = 0 then tail else v 19::tail) := by
  obtain ⟨hl,hh,hz⟩ := pos
  subst l h
  let w := v 11-v 10+1
  let j := v 10+(if w ≤ 2*v 19 then v 19-1 else v 19)
  let a := Function.update (Function.update (Function.update v 20 (2*v 19)) 21 w) 20 j
  have ca : readColor c a red blue :=
    ((col.upd r b (by decide)).upd r b (by decide)).upd r b (by decide)
  have oa : a 1 = 1 := by simp +decide [a,one]
  have ja : a 20 = j := by simp [a]
  dsimp only [bisect]
  rw [Block.eval,mid_eval v one,inspect_eval ca oa (by decide),ja,Replay.narrow]
  cases e : probe c.inspect j <;>
    simp +decide [finish,leftEdge,rightEdge,suspend,ops,Block.eval,a,After,AtCursor,one,hz] <;>
    repeat' first | apply stable_upd | decide | exact ⟨fun _ _ => rfl,rfl⟩ | apply And.intro | rfl

end Scalar
end DCH.Unified.Merger.Splitter
