module

public import DCH.Splitter.NearRun
import Mathlib.Tactic

/-! Protected search on a shared random-access slice. Probe geometric
colors through a callback. The outward stages double their step size;
after a turn the remaining bracket is narrowed by ordinary bisection.
A suspension retains its current stage and bracket. -/

@[expose] public section
namespace DCH.OracleArray
open ProtectedSearch

abbrev Bits := ℕ → Bool × Bool

structure Oracle {n : ℕ} (c : ProtectedColoring n) where
  read : Bits
  correct : ∀ i, read i=c.inspect i

theorem Oracle.test {n : ℕ} {c : ProtectedColoring n} (f : Oracle c) {lo hi j}
    (v : Valid c lo hi) (l : lo ≤ j) (r : j ≤ hi) :
    match probe f.read j with
    | .found i => c.Uncolored i ∧ (i=j ∨ i=j+1)
    | .suspend => ∀ i, ¬c.Uncolored i
    | .left => lo<j ∧ Valid c lo (j-1)
    | .right => j<hi ∧ Valid c (j+1) hi := by
  rw [show f.read=c.inspect from funext f.correct]
  exact probe_spec v l r

/-- The power of two is maintained by doubling. Its exponent witnesses
the comparison bound and does not enter a split or probe calculation. -/
inductive State {n : ℕ} (c : ProtectedColoring n) where
  | grow (lo hi stride k : ℕ) (ok : Valid c lo hi) (power : stride=2^k)
      (lEdge : lo+1=stride) (rEdge : n-hi+1=stride)
  | narrow (lo hi ceiling remain : ℕ) (ok : Valid c lo hi) (left : remain ≤ ceiling)
      (width : hi-lo+1 ≤ 2^remain) (budget : SplitterTree.bound (n := n) lo hi ceiling)

namespace State
variable {n : ℕ} {c d : ProtectedColoring n}

def moves : State c → ℕ | .grow _ _ _ k .. => k | .narrow _ _ k d .. => 2*k+1-d

def width : State c → ℕ | .grow l r .. | .narrow l r .. => r-l

def shrink (s : State c) (h : c.Shrinks d) : State d := match s with
  | .grow l r z k v pow a b => .grow l r z k (v.shrinks h) pow a b
  | .narrow l r k m v le w b => .narrow l r k m (v.shrinks h) le w b

@[simp] theorem shrink_moves (s : State c) (h : c.Shrinks d) : (s.shrink h).moves=s.moves := by cases s <;> rfl

def start (c : ProtectedColoring n) : State c :=
  .grow 0 n 1 0 ⟨Nat.zero_le _,le_rfl,Nat.zero_le _,Nat.le_of_lt_succ c.redEnd.isLt⟩ rfl rfl (by omega)

theorem depthBound {l r k stride : ℕ} (_rr : r ≤ n) (power : stride=2^k)
    (left : l+1=stride) (right : n-r+1=stride) : SplitterTree.bound (n:=n) l r k := by
  cases k with
  | zero => intro _ _ _; omega
  | succ k =>
    apply SplitterTree.bound.advance
    rw [pow_succ] at power
    have : 0<2^k := by positivity
    omega

inductive Step (s : State c)
  | found (i : ℕ) (hit : c.Uncolored i) (bounded : s.moves ≤ 2*SplitterTree.limit n i+1)
  | pause (covered : ∀ i, ¬c.Uncolored i)
  | next (t : State c) (progress : t.moves=s.moves+1) (terminates : t.width<s.width)

/-- One stage reads at most four stored colors. Bisection reads two. -/
def step (f : Oracle c) (s : State c) : Step s := by
  cases s with
  | grow lo hi stride k valid pow left right =>
    let j := min hi (lo+stride-1)
    have pos : 0<stride := pow ▸ (by positivity)
    have h : lo ≤ j ∧ j ≤ hi := ⟨le_min valid.ordered (by omega),min_le_left ..⟩
    have bound := depthBound valid.bounded pow left right
    have check := f.test valid h.1 h.2
    match seen : probe f.read j with
    | .found i =>
      rw [seen] at check
      exact .found i check.1 (by have := bound i (by rcases check.2 with rfl|rfl <;> omega)
                                      (by rcases check.2 with rfl|rfl <;> omega); change k ≤ _; omega)
    | .suspend => exact .pause (by simpa only [seen] using check)
    | .left =>
      rw [seen] at check
      exact .next (.narrow lo (j-1) k k check.2 le_rfl (by dsimp [j] at *; omega)
        (bound.narrow le_rfl (by omega))) (by simp only [moves]; omega) (by
          change j-1-lo < hi-lo; have := check.1; omega)
    | .right =>
      rw [seen] at check
      let t := max (j+1) (hi+1-stride)
      have ax := check.1
      have th : j+1 ≤ t ∧ t ≤ hi := ⟨le_max_left ..,max_le (by omega) (by omega)⟩
      have second := f.test check.2 th.1 th.2
      match seen' : probe f.read t with
      | .found i =>
        rw [seen'] at second
        exact .found i second.1 (by have := bound i (by rcases second.2 with rfl|rfl <;> omega)
                                         (by rcases second.2 with rfl|rfl <;> omega); change k ≤ _; omega)
      | .suspend => exact .pause (by simpa only [seen'] using second)
      | .right =>
        rw [seen'] at second
        exact .next (.narrow (t+1) hi k k second.2 le_rfl (by dsimp [t] at *; omega)
          (bound.narrow (by omega) le_rfl)) (by simp only [moves]; omega) (by
            change hi-(t+1) < hi-lo; have := second.1; omega)
      | .left =>
        rw [seen'] at second
        have tx := second.1
        have top := valid.bounded
        refine .next (.grow (j+1) (t-1) (2*stride) (k+1) second.2 (by rw [pow,pow_succ]; omega)
          (by dsimp [j] at *; omega) (by dsimp [t] at *; omega)) rfl ?_
        change t-1-(j+1) < hi-lo; omega
  | narrow lo hi k d valid rem w budget =>
    let j := lo+(hi-lo)/2
    have h : lo ≤ j ∧ j ≤ hi := ⟨Nat.le_add_right ..,by dsimp [j]; have := valid.ordered; omega⟩
    have check := f.test valid h.1 h.2
    match seen : probe f.read j with
    | .found i =>
      rw [seen] at check
      apply Step.found i check.1
      have := budget i (by rcases check.2 with rfl|rfl <;> omega) (by rcases check.2 with rfl|rfl <;> omega)
      change 2*k+1-d ≤ _; omega
    | .suspend => exact .pause (by simpa only [seen] using check)
    | .left =>
      rw [seen] at check
      have before := check.1
      cases d with
      | zero => simp only [pow_zero] at w; omega
      | succ d =>
        rw [pow_succ] at w
        exact .next (.narrow lo (j-1) k d check.2 (by omega) (by dsimp [j] at *; omega)
          (budget.narrow le_rfl (by omega))) (by simp only [moves]; omega)
          (by change j-1-lo < hi-lo; omega)
    | .right =>
      rw [seen] at check
      have after := check.1
      cases d with
      | zero => simp only [pow_zero] at w; omega
      | succ d =>
        rw [pow_succ] at w
        exact .next (.narrow (j+1) hi k d check.2 (by omega) (by dsimp [j] at *; omega)
          (budget.narrow (by omega) le_rfl)) (by simp only [moves]; omega)
          (by change hi-(j+1) < hi-lo; omega)

inductive Reply (c : ProtectedColoring n)
  | split (i : ℕ) (real : c.Uncolored i)
  | pause (t : State c) (covered : ∀ i, ¬c.Uncolored i)

structure Run (s : State c) where
  reply : Reply c
  rounds : ℕ
  account : match reply with
    | .split i _ => s.moves+rounds ≤ 2*SplitterTree.limit n i+2
    | .pause t _ => s.moves+rounds=t.moves+1

def query (f : Oracle c) (s : State c) : Run s :=
  match step f s with
  | .found i hit budget => ⟨.split i hit,1,by change s.moves+1 ≤ _; omega⟩
  | .pause h => ⟨.pause s h,1,rfl⟩
  | .next t inc _ =>
    let r := query f t
    ⟨r.reply,r.rounds+1,by
      have h := r.account
      cases e : r.reply with
      | split i _ => rw [e] at h; change s.moves+(r.rounds+1) ≤ _; omega
      | pause u _ => rw [e] at h; change s.moves+(r.rounds+1)=u.moves+1; omega⟩
termination_by s.width

end State
end DCH.OracleArray
