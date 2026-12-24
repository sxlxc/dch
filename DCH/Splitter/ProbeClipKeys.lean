module

public import DCH.Splitter.ProbeShared
public import DCH.Splitter.ProbeTrial
import Mathlib.Tactic

/-! Recover a clipped color threshold without knowing its rank. At a cached separator compare its own bit and the successor's bit, treating the two window endpoints as sentinels. The temporary key view changes comparisons only, sharing every link. -/
@[expose] public section
namespace DCH.OracleArray.ProbeTree
open ProtectedSearch

variable {α : Type} {n : ℕ} {c d : ProtectedColoring n}


namespace Interval
open FingerTree
variable {ι : Type} {t : Links ι ℕ} {L : Layout t}


/-- All values less than, equal to or greater than the distinguished
leaf are represented by 0, 1 and 2. -/
def compare (test : ℕ → Bool) (lo hi x : ℕ) : ℕ :=
  if x<lo then 0 else if hi<x then 2
  else if x<hi ∧ test (x+2) then 0
  else if lo<x ∧ !test (x+1) then 2
  else 1

def view (t : Links ι ℕ) (test : ℕ → Bool) (lo hi : ℕ) : Links ι ℕ :=
  { t with low := fun u => compare test lo hi (t.low u)
           high := fun u => compare test lo hi (t.high u) }

def shape (L : Layout t) (test : ℕ → Bool) (lo hi : ℕ) : Layout (view t test lo hi) :=
  ⟨L.n,L.height,L.rootHeight,L.start,L.stop,L.nonempty,L.bounded,L.hbound,L.rootCovers,
    L.ascends,L.contains,L.prev_none,L.prev_some,L.next_none,L.next_some,L.leaf,L.leafWidth,
    L.parentChild,L.childrenHeight,L.childrenStart,L.childrenStop,L.childrenJoin⟩

variable {w : Span L} {test : ℕ → Bool} {threshold lo hi : ℕ}

def target (lo hi threshold : ℕ) := max lo (min hi (threshold-1))

theorem comparison (checked : ∀i,test i=true ↔ i≤threshold) (ord : lo≤hi) (x : ℕ) :
    (compare test lo hi x<1 ↔ x<target lo hi threshold) ∧
    (1<compare test lo hi x ↔ target lo hi threshold<x) := by
  have miss (i : ℕ) : test i=false ↔ threshold< i := by
    rw [←Bool.not_eq_true,checked,not_le]
  simp only [compare,target,Bool.not_eq_true',checked,miss]
  split_ifs <;> omega

theorem key_at (keys : Ranked L) (checked : ∀i,test i=true ↔ i≤threshold)
    (ord : lo≤hi) (stop : hi<L.n) :
    (shape L test lo hi).Key 1 (target lo hi threshold) := by
  refine ⟨show target lo hi threshold<L.n by unfold target;omega,?_,?_⟩
  · intro u
    have z := (comparison checked ord (t.low u)).2
    rw [keys.low] at z
    change 1<compare test lo hi (t.low u) ↔ target lo hi threshold<L.start u
    rw [keys.low]
    exact z
  · intro u
    change compare test lo hi (t.high u)<1 ↔ L.stop u≤target lo hi threshold
    rw [(comparison checked ord _).1]
    have := keys.high u
    omega

/-- Application of the finger search with this comparison callback.
The result is the absolute leaf key, read in the original index. -/
def locate (t : Links ι ℕ) (height : ℕ) (test : ℕ → Bool) (lo hi : ℕ) (a b : ι) : ℕ × ℕ :=
  let q := find (view t test lo hi) 1 height a b
  (t.low q.1,q.2+1)

theorem locate_spec (keys : Ranked L) (e : Ends w)
    (checked : ∀i,test i=true ↔ i≤threshold)
    (l : w.base≤lo) (ord : lo≤hi) (h : hi<w.past) :
    let x := target lo hi threshold
    let q := locate t L.rootHeight test lo hi e.first e.last
    q.1=x ∧ q.2≤2*allowance w (x+1)+3 := by
  let W : Span (shape L test lo hi) := ⟨w.base,w.past,w.proper,w.bounded⟩
  let ends : Ends W := ⟨e.first,e.last,e.hfirst,e.hlast,e.low,e.high⟩
  let x := target lo hi threshold
  have key : (shape L test lo hi).Key 1 (x+1-1) := key_at keys checked ord (h.trans_le w.bounded)
  have q := find_spec ends key
    (show W.base<x+1 by change w.base<x+1;unfold x target;omega)
    (show x+1≤W.past by change x+1≤w.past;unfold x target;omega)
  let z := find (view t test lo hi) 1 L.rootHeight e.first e.last
  have eq : L.start z.1=x := q.1
  have fee : z.2≤2*allowance w (x+1)+2 := q.2.2
  exact ⟨(keys.low _).trans eq,Nat.succ_le_succ fee⟩

end Interval
end DCH.OracleArray.ProbeTree
