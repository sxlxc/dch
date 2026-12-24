module

public import DCH.Splitter.ProbeRise
import Mathlib.Tactic

/-! A resumable search on a subinterval of the original tree. Each charged round looks at at most four adjacent pairs or descends one node of arity at most four. -/
@[expose] public section
namespace DCH.OracleArray.ProbeTree
open ProtectedSearch

variable {α : Type} {n : ℕ} {c d : ProtectedColoring n}


namespace Interval
open FingerTree
variable {ι : Type} {t : Links ι ℕ} {L : Layout t}


variable {w : Span L} {u v : ProtectedColoring L.n}

inductive Position (w : Span L) (u : ProtectedColoring L.n) where
  | up (s : Fringe w u) (hb : Budget w s.lo s.hi s.depth)
  | down (peak : ℕ) (s : SplitterTree.NodeBracket u) (height : L.height s.node≤peak)
      (hb : Budget w s.lo s.hi peak)

def Position.moves : Position w u → ℕ
  | .up s _ => s.depth
  | .down d s .. => 2*d+1-L.height s.node

def Position.fuel : Position w u → ℕ
  | .up s _ => 2*L.rootHeight+2-s.depth
  | .down _ s .. => L.height s.node+1

def Position.shrink (s : Position w u) (hm : u.Shrinks v) : Position w v :=
  match s with
  | .up s hb => .up (s.shrink hm) hb
  | .down peak s hh hb => .down peak {s with bracket := s.bracket.shrinks hm} hh hb

theorem Position.shrink_moves (s : Position w u) (hm : u.Shrinks v) :
    (s.shrink hm).moves=s.moves := by cases s <;> rfl

theorem Position.moves_le (s : Position w u) : s.moves ≤ 2*w.size+5 := by
  have bound {a b d : ℕ} (h : Budget w a b d) (le : a ≤ b) : d ≤ w.size+2 := by
    have lim := h a le_rfl (by omega)
    unfold allowance SplitterTree.limit at lim
    have := Nat.log2_le_self (min (a-w.base) (w.size+1-(a-w.base)))
    omega
  cases s with
  | up s b => rw [moves];have := bound b s.valid.ordered;omega
  | down _ s _ b => rw [moves];have := bound b s.bracket.ordered;omega

inductive Move (s : Position w u)
  | found (i : ℕ) (answer : u.Uncolored i) (cost : s.moves≤2*allowance w i+1)
  | pause (covered : ∀i,¬u.Uncolored i)
  | next (state : Position w u) (inc : state.moves=s.moves+1) (dec : state.fuel<s.fuel)

def step (s : Position w u) : Move s :=
  match s with
  | .up q hb =>
    match choose q with
    | .found i hi near => .found i hi (by
        change q.depth≤_;have := hb i near.1 near.2;omega)
    | .pause cov => .pause cov
    | .turn node level ns =>
      .next (.down q.depth node level.le (hb.narrow ns.1 ns.2))
        (by change 2*q.depth+1-L.height node.node=q.depth+1;omega)
        (by change L.height node.node+1<2*L.rootHeight+2-q.depth
            have := L.hbound node.node;omega)
    | .up r =>
      .next (.up r.next r.pay) r.level (by
        have hh := L.hbound r.next.left
        rw [r.next.lh] at hh
        change 2*L.rootHeight+2-r.next.depth<2*L.rootHeight+2-q.depth
        have := r.level
        omega)
  | .down peak q hh hb =>
    match SplitterTree.descend q with
    | .found i hi near => .found i hi (by
        have := hb i near.1 near.2
        change 2*peak+1-L.height q.node≤_
        omega)
    | .pause cov => .pause cov
    | .descend q' lvl ns =>
      .next (.down peak q' (by omega) (hb.narrow ns.1 ns.2))
        (by change 2*peak+1-L.height q'.node=2*peak+1-L.height q.node+1;omega)
        (by change L.height q'.node+1<L.height q.node+1;omega)

inductive Reply (w : Span L) (u : ProtectedColoring L.n)
  | found (i : ℕ) (answer : u.Uncolored i)
  | pause (next : Position w u) (covered : ∀i,¬u.Uncolored i)

structure Output (s : Position w u) where
  reply : Reply w u
  rounds : ℕ
  contract : match reply with
    | .found i _ => s.moves+rounds≤2*allowance w i+2
    | .pause next _ => s.moves+rounds=next.moves+1

def run (s : Position w u) : Output s :=
  match step s with
  | .found i answer cost => ⟨.found i answer,1,by change s.moves+1≤_;omega⟩
  | .pause cov => ⟨.pause s cov,1,rfl⟩
  | .next new inc dec =>
    let res := run new
    ⟨res.reply,res.rounds+1,by
      have hk := res.contract
      cases he : res.reply with
      | found i hi => rw [he] at hk;change s.moves+(res.rounds+1)≤_;omega
      | pause n cov => rw [he] at hk;change s.moves+(res.rounds+1)=_;omega⟩
termination_by s.fuel

end Interval
end DCH.OracleArray.ProbeTree
