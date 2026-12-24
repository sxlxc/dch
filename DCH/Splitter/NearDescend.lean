module

public import DCH.Splitter.NearSearch
import Mathlib.Tactic

/-! Protected descent within a chosen subtree. Scanning a node's at most
four child separators retains the current bracket. A suspended scan can be
restarted at the same node at constant cost. -/

@[expose] public section
namespace DCH.SplitterTree
open FingerTree ProtectedSearch
variable {ι α : Type*} {t : Links ι α} {L : Layout t} {c : ProtectedColoring L.n}

inductive Down (c : ProtectedColoring L.n) (h lo hi : ℕ) where
  | found (i : ℕ) (ok : c.Uncolored i) (near : lo ≤ i ∧ i ≤ hi+1)
  | pause (covered : ∀ i, ¬ c.Uncolored i)
  | descend (b : NodeBracket c) (smaller : L.height b.node+1 = h) (nested : lo ≤ b.lo ∧ b.hi ≤ hi)

def Down.widen {h lo hi a b} (res : Down c h a b) (low : lo ≤ a) (high : b ≤ hi) : Down c h lo hi :=
  match res with
  | .found i ok near => .found i ok ⟨low.trans near.1,by omega⟩
  | .pause cov => .pause cov
  | .descend node smaller nested => .descend node smaller ⟨low.trans nested.1,nested.2.trans high⟩

/-- All residual boundaries lie in the span of the remaining children. -/
def scanChildren (h : ℕ) (lo hi : ℕ) (v : Valid c lo hi) (u : ι) (us : List ι)
    (lower : L.start u ≤ lo) (upper : hi ≤ L.stop ((u::us).getLast (by simp)))
    (level : ∀ w ∈ u::us, L.height w+1 = h)
    (chain : (u::us).IsChain (fun a b => L.stop a = L.start b)) : Down c h lo hi :=
  match us with
  | [] => .descend ⟨u,lo,hi,v,lower,upper⟩ (level u (by simp)) ⟨le_rfl,le_rfl⟩
  | w::tail =>
    let j := L.stop u
    if left : hi ≤ j then
      .descend ⟨u,lo,hi,v,lower,left⟩ (level u (by simp)) ⟨le_rfl,le_rfl⟩
    else if after_ : j ≤ lo then
      scanChildren h lo hi v w tail (by rw [← (List.isChain_cons_cons.mp chain).1]; exact after_)
        upper (fun x hx => level x (List.mem_cons_of_mem _ hx)) (List.isChain_cons_cons.mp chain).2
    else
      have hs := probe_spec v (j := j) (by omega) (by omega)
      match e : probe c.inspect j with
      | .found i => .found i (by rw [e] at hs; exact hs.1) (by rw [e] at hs; have hv := v.ordered; rcases hs.2 with rfl|rfl <;> omega)
      | .suspend => .pause (by simpa only [e] using hs)
      | .left => .descend ⟨u,lo,j-1,(by rw [e] at hs; exact hs.2),lower,by dsimp [j]; omega⟩
          (level u (by simp)) ⟨le_rfl,by change j-1 ≤ hi; omega⟩
      | .right =>
        have rr : j < hi ∧ Valid c (j+1) hi := by simpa only [e] using hs
        (scanChildren h (j+1) hi rr.2 w tail
          (by rw [← (List.isChain_cons_cons.mp chain).1]; dsimp [j]; omega)
          upper (fun x hx => level x (List.mem_cons_of_mem _ hx)) (List.isChain_cons_cons.mp chain).2).widen (by omega) le_rfl
termination_by us.length

/-- At a leaf there are at most two neighboring boundary ranks. -/
def leafTest (lo hi : ℕ) (v : Valid c lo hi) (narrow : hi ≤ lo+1) : Down c 0 lo hi :=
  let hs := probe_spec v (j := lo) le_rfl v.ordered
  match e : probe c.inspect lo with
  | .found i => .found i (by rw [e] at hs; exact hs.1) (by rw [e] at hs; have hv := v.ordered; rcases hs.2 with rfl|rfl <;> omega)
  | .suspend => .pause (by simpa only [e] using hs)
  | .left => False.elim (by rw [e] at hs; exact (lt_irrefl lo) hs.1)
  | .right =>
    have rr : lo < hi ∧ Valid c (lo+1) hi := by simpa only [e] using hs
    have eq : lo+1 = hi := by omega
    have hs' := probe_spec rr.2 (j := hi) eq.le le_rfl
    match e' : probe c.inspect hi with
    | .found i => .found i (by rw [e'] at hs'; exact hs'.1) (by rw [e'] at hs'; rcases hs'.2 with rfl|rfl <;> omega)
    | .suspend => .pause (by simpa only [e'] using hs')
    | .left => False.elim (by rw [e'] at hs'; have := hs'.1; omega)
    | .right => False.elim (by rw [e'] at hs'; exact (lt_irrefl hi) hs'.1)

def descend (b : NodeBracket c) : Down c (L.height b.node) b.lo b.hi := by
  cases hc : t.children b.node with
  | none =>
    have hh := (L.leaf _).mp hc
    rw [hh]
    apply leafTest b.lo b.hi b.bracket
    have hw := L.leafWidth _ hh
    have := b.left
    have := b.right
    omega
  | some cs =>
    have hh := L.childrenHeight _ _ hc
    have hs := L.childrenStart _ _ hc
    have he := L.childrenStop _ _ hc
    have hj := L.childrenJoin _ _ hc
    cases cs with
    | two u w =>
      apply scanChildren _ _ _ b.bracket u [w] _ _ hh hj <;>
        simp [Children.list] at hs he <;> simp [hs,he,b.left,b.right]
    | three u v w =>
      apply scanChildren _ _ _ b.bracket u [v,w] _ _ hh hj <;>
        simp [Children.list] at hs he <;> simp [hs,he,b.left,b.right]
    | four u v w z =>
      apply scanChildren _ _ _ b.bracket u [v,w,z] _ _ hh hj <;>
        simp [Children.list] at hs he <;> simp [hs,he,b.left,b.right]

end DCH.SplitterTree
