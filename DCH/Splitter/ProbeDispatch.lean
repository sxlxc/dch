module

public import DCH.Splitter.ProbePorts
import Mathlib.Tactic

/-! A low or high separator comparison uses its cached endpoint and one successor. This gives exactly the clipped search inputs without an ordinal lookup, including both colors and both query times. -/
@[expose] public section
namespace DCH.OracleArray.ProbeTree
open ProtectedSearch

variable {α : Type} {n : ℕ} {c d : ProtectedColoring n}


namespace Interval
open FingerTree
variable {ι : Type} {t : Links ι ℕ} {L : Layout t}


variable {w : Span L} {col : ProtectedColoring w.size} {test : ι → Bool × Bool}

def color (e : Ends w) (test : ι → Bool × Bool) (bit : Bool × Bool → Bool)
    (lo hi : ℕ) (u : ι) :=
  let x := t.low u
  if x<lo then 0 else if hi<x then 2
  else if x<hi ∧ bit (successor e test u) then 0
  else if lo<x ∧ !(bit (clipped e test u)) then 2
  else 1

def tested (ports : Ports L) (e : Ends w) (test : ι → Bool × Bool)
    (bit : Bool × Bool → Bool) (lo hi : ℕ) : Links ι ℕ :=
  let key := color e test bit lo hi
  { t with low := fun u => key (ports.first u)
           high := fun u => key (ports.last u) }

theorem compare_leaf (keys : Ranked L) (e : Ends w) (ready : Local w col test)
    (bit : Bool × Bool → Bool) (lo hi : ℕ) (u : ι) (leaf : L.height u=0) :
    color e test bit lo hi u=
      compare (fun j => bit ((w.pad col).inspect j)) lo hi (L.start u) := by
  rw [color,keys.low,at_next keys e ready _ leaf,at_leaf keys e ready _ leaf]
  rfl

theorem compare_keys (keys : Ranked L) (ports : Ports L) (e : Ends w)
    (ready : Local w col test) (bit : Bool × Bool → Bool) (lo hi : ℕ) :
    tested ports e test bit lo hi=view t (fun j => bit ((w.pad col).inspect j)) lo hi := by
  have a : (fun u => color e test bit lo hi (ports.first u))=
      (fun u => compare (fun j => bit ((w.pad col).inspect j)) lo hi (t.low u)) := by
    funext u
    rw [compare_leaf keys e ready _ _ _ _ (ports.firstLevel _),ports.firstRank,keys.low]
  have b : (fun u => color e test bit lo hi (ports.last u))=
      (fun u => compare (fun j => bit ((w.pad col).inspect j)) lo hi (t.high u)) := by
    funext u
    have rank : L.start (ports.last u)=t.high u := by
      have := L.leafWidth _ (ports.lastLevel u)
      have := ports.lastRank u
      have := keys.high u
      omega
    rw [compare_leaf keys e ready _ _ _ _ (ports.lastLevel _),rank]
  dsimp only [tested]
  rw [a,b]
  rfl

def search (ports : Ports L) (e : Ends w) (test : ι → Bool × Bool)
    (bit : Bool × Bool → Bool) (lo hi : ℕ) : ℕ × ℕ :=
  let q := find (tested ports e test bit lo hi) 1 L.rootHeight e.first e.last
  (t.low q.1,q.2+1)

def probeCaps (ports : Ports L) (e : Ends w) (test : ι → Bool × Bool)
    (bit : Bool × Bool → Bool) (k : ℕ) : Caps :=
  let l := search ports e test bit w.base (limitKey w k)
  let r := search ports e test bit (beginKey w k) (w.past-1)
  let a := if bit (test e.first) then l.1+1-w.base else 0
  ⟨a,r.1+1-w.base,l.2+r.2+4⟩

theorem probe_caps (keys : Ranked L) (ports : Ports L) (e : Ends w)
    (ready : Local w col test) (bit : Bool × Bool → Bool) (k : ℕ) :
    probeCaps ports e test bit k=caps e (fun j => bit ((w.pad col).inspect j)) k := by
  have first := ready _ e.hfirst e.low.ge (e.low ▸ w.proper)
  rw [e.low] at first
  unfold probeCaps search
  rw [compare_keys keys ports e ready,compare_keys keys ports e ready,first]
  rfl

end Interval
end DCH.OracleArray.ProbeTree
