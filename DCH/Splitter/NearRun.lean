module

public import DCH.Splitter.NearDescend
import Mathlib.Tactic

/-! Executable suspension/resumption of endpoint and subtree search. A
lifetime counter is ghost state: each permanent transition increases it by
one, and at a reported index it is bounded by its nearer endpoint distance. -/

@[expose] public section
namespace DCH.SplitterTree
open FingerTree ProtectedSearch
variable {ι α : Type*} {t : Links ι α} {L : Layout t}

/-- At a successful pivot its left inclusive child has size `i` and its
right inclusive child has size `n+1-i`. -/
def limit (n i : ℕ) := (min i (n+1-i)).log2+1

def bound {n : ℕ} (lo hi depth : ℕ) :=
  ∀ i : ℕ, lo ≤ i → i ≤ hi+1 → depth ≤ limit n i

theorem bound.narrow {n lo hi a b depth} (old : bound (n := n) lo hi depth)
    (left : lo ≤ a) (right : b ≤ hi) : bound (n := n) a b depth :=
  fun i h₁ h₂ => old i (left.trans h₁) (by omega)

theorem bound.advance {n lo hi d} (size : 2^d ≤ lo ∧ 2^d ≤ n-hi) : bound (n := n) lo hi (d+1) := by
  intro i hl hr
  have h : 2^d ≤ min i (n+1-i) := by omega
  have hp : 0 < 2^d := by positivity
  have := (Nat.le_log2 (by omega : min i (n+1-i) ≠ 0)).mpr h
  unfold limit
  omega

inductive State (c : ProtectedColoring L.n) where
  | up (s : Guards c) (hb : bound (n := L.n) s.lo s.hi s.depth)
  | down (peak : ℕ) (s : NodeBracket c) (height : L.height s.node ≤ peak)
      (hb : bound (n := L.n) s.lo s.hi peak)

def State.moves {c : ProtectedColoring L.n} : State c → ℕ
  | .up s _ => s.depth
  | .down d s _ _ => 2*d+1-L.height s.node

def State.fuel {c : ProtectedColoring L.n} : State c → ℕ
  | .up s _ => 2*L.rootHeight+2-s.depth
  | .down _ s _ _ => L.height s.node+1

def State.shrinks {c d : ProtectedColoring L.n} (s : State c) (hm : c.Shrinks d) : State d :=
  match s with
  | .up s hb => .up (s.shrinks hm) hb
  | .down peak s hh hb => .down peak {s with bracket := s.bracket.shrinks hm} hh hb

theorem State.shrinks_moves {c d : ProtectedColoring L.n} (s : State c) (hm : c.Shrinks d) :
    (s.shrinks hm).moves = s.moves := by cases s <;> rfl

inductive Action {c : ProtectedColoring L.n} (s : State c)
  | found (i : ℕ) (answer : c.Uncolored i) (cost : s.moves ≤ 2*limit L.n i+1)
  | pause (covered : ∀ i, ¬ c.Uncolored i)
  | next (state : State c) (inc : state.moves = s.moves+1) (dec : state.fuel < s.fuel)

def step {c : ProtectedColoring L.n} (s : State c) : Action s :=
  match s with
  | .up q hb =>
    match choose q with
    | .found i hi near => .found i hi (by
        change q.depth ≤ _; have := hb i near.1 near.2; omega)
    | .pause cov => .pause cov
    | .node node level ns =>
      .next (.down q.depth node level.le (hb.narrow ns.1 ns.2))
        (by change 2*q.depth+1-L.height node.node = q.depth+1; omega)
        (by change L.height node.node+1 < 2*L.rootHeight+2-q.depth
            have hd := L.hbound node.node
            omega)
    | .next q' lvl size _ =>
      .next (.up q' (lvl ▸ bound.advance size)) lvl (by
        have hh := L.hbound q'.left
        rw [q'.lheight] at hh
        change 2*L.rootHeight+2-q'.depth < 2*L.rootHeight+2-q.depth
        omega)
  | .down peak q hh hb =>
    match descend q with
    | .found i hi near => .found i hi (by
        have := hb i near.1 near.2
        change 2*peak+1-L.height q.node ≤ _
        omega)
    | .pause cov => .pause cov
    | .descend q' lvl ns =>
      .next (.down peak q' (by omega) (hb.narrow ns.1 ns.2))
        (by change 2*peak+1-L.height q'.node = 2*peak+1-L.height q.node+1; omega)
        (by change L.height q'.node+1 < L.height q.node+1; omega)

inductive Reply (c : ProtectedColoring L.n)
  | found (i : ℕ) (answer : c.Uncolored i)
  | pause (next : State c) (covered : ∀ i, ¬ c.Uncolored i)

structure Result {c : ProtectedColoring L.n} (s : State c) where
  reply : Reply c
  rounds : ℕ
  contract : match reply with
    | .found i _ => s.moves+rounds ≤ 2*limit L.n i+2
    | .pause next _ => s.moves+rounds = next.moves+1

def run {c : ProtectedColoring L.n} (s : State c) : Result s :=
  match step s with
  | .found i answer cost => ⟨.found i answer,1,by change s.moves+1 ≤ _; omega⟩
  | .pause cov => ⟨.pause s cov,1,rfl⟩
  | .next new inc dec =>
    let res := run new
    ⟨res.reply,res.rounds+1,by
      have hk := res.contract
      cases he : res.reply with
      | found i hi => rw [he] at hk; change s.moves+(res.rounds+1) ≤ _; omega
      | pause n cov => rw [he] at hk; change s.moves+(res.rounds+1) = _; omega⟩
termination_by s.fuel

def start (c : ProtectedColoring L.n) (l r : ι) (lh : L.height l = 0) (rh : L.height r = 0)
    (first : L.start l = 0) (last : L.stop r = L.n) : State c :=
  .up ⟨l,r,0,lh,rh,first,last,0,L.n,
    ⟨Nat.zero_le _,le_rfl,Nat.zero_le _,Nat.le_of_lt_succ c.redEnd.isLt⟩,
    Nat.zero_le _,(L.bounded r).trans (by omega) |>.trans' (L.nonempty r).le⟩
    (fun _ _ _ => Nat.zero_le _)

end DCH.SplitterTree
