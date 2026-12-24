module

public import DCH.Splitter.ProbeDeterministic
import Mathlib.Tactic

/-! Replace the virtual rank tests used by a clipped search with actual local leaf comparisons. A node carries the two leaf fingers of its subtree and each leaf has its two neighbors. -/
@[expose] public section
namespace DCH.OracleArray.ProbeTree
open ProtectedSearch

variable {α : Type} {n : ℕ} {c d : ProtectedColoring n}


namespace Interval
open FingerTree
variable {ι : Type} {t : Links ι ℕ} {L : Layout t}


variable {w : Span L} {col : ProtectedColoring w.size}

/-- The two extra fields of each node are copied from the first and last
child during bulk loading. They are independent of every subsequent split. -/
structure Ports (L : Layout t) where
  first : ι → ι
  last : ι → ι
  firstLevel : ∀u,L.height (first u)=0
  lastLevel : ∀u,L.height (last u)=0
  firstRank : ∀u,L.start (first u)=L.start u
  lastRank : ∀u,L.stop (last u)=L.stop u

def clipped (e : Ends w) (test : ι → Bool × Bool) (leaf : ι) : Bool × Bool :=
  if t.low leaf<t.low e.first then (true,false)
  else if t.high e.last<t.low leaf then (false,true)
  else test leaf

def Local (w : Span L) (col : ProtectedColoring w.size) (test : ι → Bool × Bool) :=
  ∀u,L.height u=0 → w.base≤L.start u → L.start u<w.past →
    test u=(w.pad col).inspect (L.start u+1)

variable {test : ι → Bool × Bool}

theorem at_leaf (keys : Ranked L) (e : Ends w) (ready : Local w col test)
    (u : ι) (leaf : L.height u=0) :
    clipped e test u=(w.pad col).inspect (L.start u+1) := by
  have h : t.high e.last+1=w.past := (keys.high _).trans e.high
  rw [clipped,keys.low,keys.low,e.low]
  split
  · rw [Span.inspect,ite_eq_left (by omega)]
  · split
    · rw [Span.inspect,ite_eq_right (by omega),ite_eq_left (by omega)]
    · exact ready _ leaf (by omega) (by omega)

def successor (e : Ends w) (test : ι → Bool × Bool) (u : ι) :=
  (t.next u).elim (false,true) (clipped e test)

def predecessor (e : Ends w) (test : ι → Bool × Bool) (u : ι) :=
  (t.prev u).elim (true,false) (clipped e test)

theorem at_next (keys : Ranked L) (e : Ends w) (ready : Local w col test)
    (u : ι) (leaf : L.height u=0) :
    successor e test u=(w.pad col).inspect (L.start u+2) := by
  have width := L.leafWidth _ leaf
  rw [successor]
  cases h : t.next u with
  | none =>
    have := L.next_none _ h
    have := w.bounded
    have := w.proper
    rw [Span.inspect,ite_eq_right (by omega),ite_eq_left (by omega)]
    rfl
  | some v =>
    obtain ⟨level,rank⟩ := L.next_some _ _ h
    exact (at_leaf keys e ready v (level.trans leaf)).trans
      (by rw [rank,width])

theorem at_prev (keys : Ranked L) (e : Ends w) (ready : Local w col test)
    (u : ι) (leaf : L.height u=0) :
    predecessor e test u=(w.pad col).inspect (L.start u) := by
  rw [predecessor]
  cases h : t.prev u with
  | none =>
    rw [Span.inspect,ite_eq_left (by rw [L.prev_none _ h];omega)]
    rfl
  | some v =>
    obtain ⟨level,rank⟩ := L.prev_some _ _ h
    exact (at_leaf keys e ready v (level.trans leaf)).trans
      (by rw [←L.leafWidth _ (level.trans leaf),rank])

theorem guards (keys : Ranked L) (ports : Ports L) (e : Ends w) (ready : Local w col test)
    (u : ι) :
    let inspect := (w.pad col).inspect
    let first := ports.first u
    let last := ports.last u
    (predecessor e test first,clipped e test first)=(inspect (L.start u),inspect (L.start u+1)) ∧
    (clipped e test last,successor e test last)=(inspect (L.stop u),inspect (L.stop u+1)) := by
  dsimp only
  have right : L.start (ports.last u)+1=L.stop u :=
    (L.leafWidth _ (ports.lastLevel _)).symm.trans (ports.lastRank _)
  rw [at_prev keys e ready _ (ports.firstLevel _),at_leaf keys e ready _ (ports.firstLevel _),
    at_leaf keys e ready _ (ports.lastLevel _),at_next keys e ready _ (ports.lastLevel _),
    ports.firstRank,show L.start (ports.last u)+2=L.stop u+1 by omega,right]
  exact ⟨rfl,rfl⟩

end Interval
end DCH.OracleArray.ProbeTree
