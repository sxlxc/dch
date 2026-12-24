module

public import DCH.Splitter.TreeQuery
public import DCH.Splitter.ProtectedSlice
import Mathlib.Tactic

/-! Protected search starting at the two ends of an arbitrary interval in a single shared level-linked tree. The bracket uses absolute boundary coordinates only to specify the records. Both children keep using the same tree. -/
@[expose] public section
namespace DCH.OracleArray.ProbeTree
open ProtectedSearch

variable {α : Type} {n : ℕ} {c d : ProtectedColoring n}


namespace Interval
open FingerTree
variable {ι : Type} {t : Links ι ℕ} {L : Layout t}


/-- Half-open global leaf interval. Its real protected ranks start at
`base+1` and end at `past`. -/
structure Span (L : Layout t) where
  base : ℕ
  past : ℕ
  proper : base < past
  bounded : past ≤ L.n

variable {w : Span L} {color : ProtectedColoring L.n}

def Span.size (w : Span L) := w.past-w.base

def allowance (w : Span L) (i : ℕ) := SplitterTree.limit w.size (i-w.base)

def Budget (w : Span L) (lo hi d : ℕ) : Prop :=
  ∀i,lo≤ i → i≤hi+1 → d≤allowance w i

theorem Budget.narrow {lo hi a b d : ℕ} (h : Budget w lo hi d) (l : lo ≤ a) (r : b ≤ hi) :
    Budget w a b d := fun i x y => h i (by omega) (by omega)

theorem Budget.raise {lo hi d : ℕ}
    (ord : lo ≤ hi) (l : w.base+2^d ≤ lo) (r : hi+2^d ≤ w.past) : Budget w lo hi (d+1) := by
  have high : 2^d≤w.size-(hi-w.base) := by unfold Span.size;omega
  have b := SplitterTree.bound.advance (n:=w.size) (lo:=lo-w.base) (hi:=hi-w.base)
    ⟨by omega,high⟩
  intro i first last
  exact b (i-w.base) (by omega) (by omega)

/-- A pair of level fingers pointing at subtrees. The region still
requiring inspection is clipped by the two retained rank guards. -/
structure Fringe (w : Span L) (color : ProtectedColoring L.n) where
  left : ι
  right : ι
  depth : ℕ
  lh : L.height left=depth
  rh : L.height right=depth
  lo : ℕ
  hi : ℕ
  valid : Valid color lo hi
  within : w.base≤lo ∧ hi≤w.past
  across : L.start left≤lo ∧ hi≤L.stop right
  forward : w.base<L.stop left ∧ L.start right<w.past

def Fringe.shrink (f : Fringe w color) {later : ProtectedColoring L.n}
    (h : color.Shrinks later) : Fringe w later :=
  { f with valid := f.valid.shrinks h }

/-- A successful move past both subtrees has retained the two inward
neighbors of their cached end fingers. -/
structure Beyond (f : Fringe w color) where
  lo : ℕ
  hi : ℕ
  valid : Valid color lo hi
  subset : f.lo≤lo ∧ hi≤f.hi
  passed : L.stop f.left<lo ∧ hi<L.start f.right
  guards : lo≤color.redEnd.val ∧ color.beforeBlue.val≤hi

inductive Sight (f : Fringe w color) where
  | found (i : ℕ) (free : color.Uncolored i) (near : f.lo≤ i ∧ i≤f.hi+1)
  | pause (covered : ∀i,¬color.Uncolored i)
  | turn (b : SplitterTree.NodeBracket color) (level : L.height b.node=f.depth)
      (near : f.lo≤b.lo ∧ b.hi≤f.hi)
  | beyond (more : Beyond f)

/-- At most two adjacent pairs are inspected. A clamp to a bracket
endpoint reuses its retained finger. -/
def look (f : Fringe w color) : Sight f :=
  let a := max f.lo (min (L.stop f.left) f.hi)
  have ha : f.lo≤a ∧ a≤f.hi := ⟨le_max_left ..,max_le f.valid.ordered (min_le_right ..)⟩
  have chk := probe_spec f.valid ha.1 ha.2
  match e : probe color.inspect a with
  | .found i =>
    .found i (by rw [e] at chk; exact chk.1)
      (by rw [e] at chk;rcases chk.2 with rfl|rfl <;> omega)
  | .suspend => .pause (by simpa only [e] using chk)
  | .left =>
    have go : f.lo<a ∧ Valid color f.lo (a-1) := by simpa only [e] using chk
    .turn ⟨f.left,f.lo,a-1,go.2,f.across.1,by dsimp [a] at *;omega⟩ f.lh
      ⟨le_rfl,by change a-1≤f.hi;omega⟩
  | .right =>
    have go : a<f.hi ∧ Valid color (a+1) f.hi := by simpa only [e] using chk
    let b := max (a+1) (min (L.start f.right) f.hi)
    have hb : a+1≤b ∧ b≤f.hi := ⟨le_max_left ..,max_le (by omega) (min_le_right ..)⟩
    have chk' := probe_spec go.2 hb.1 hb.2
    match e' : probe color.inspect b with
    | .found i =>
      .found i (by rw [e'] at chk'; exact chk'.1)
        (by rw [e'] at chk';rcases chk'.2 with rfl|rfl <;> omega)
    | .suspend => .pause (by simpa only [e'] using chk')
    | .right =>
      have gg : b<f.hi ∧ Valid color (b+1) f.hi := by simpa only [e'] using chk'
      .turn ⟨f.right,b+1,f.hi,gg.2,by dsimp [b] at *;omega,f.across.2⟩ f.rh
        ⟨by change f.lo≤b+1;omega,le_rfl⟩
    | .left =>
      have gg : a+1<b ∧ Valid color (a+1) (b-1) := by simpa only [e'] using chk'
      have low : a+1≤color.redEnd.val := by
        simp only [probe,ProtectedColoring.inspect,Prod.mk.injEq,decide_eq_true_eq,
          decide_eq_false_iff_not,Bool.and_eq_true] at e
        split_ifs at e;omega
      have high : color.beforeBlue.val≤b-1 := by
        simp only [probe,ProtectedColoring.inspect,Prod.mk.injEq,decide_eq_true_eq,
          decide_eq_false_iff_not,Bool.and_eq_true] at e'
        split_ifs at e';omega
      .beyond ⟨a+1,b-1,gg.2,by omega,by dsimp [b,a] at *;omega,low,high⟩

end Interval
end DCH.OracleArray.ProbeTree
