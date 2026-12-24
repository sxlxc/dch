module

public import DCH.IntervalTree.Endpoints
import Mathlib.Tactic

/-! Split budgets of the historical endpoint B-tree (§3.6.4). The
exceptional root is kept out of the final population measure. When that
root splits, both halves are new ordinary nodes at the old root height. -/

@[expose] public section
namespace DCH.IntervalTree.BTree
variable {α : Type*}

def mass {g} (price : ℕ → ℕ) : {h : ℕ} → Tree α g h → ℕ
  | 0,_ => price 0
  | h+1,t => price (h+1) + (t.val.map (mass price)).sum

def Root.budget {g} (price : ℕ → ℕ) : Root α g → ℕ
  | .empty | .one _ => 0
  | .node cs _ => (cs.map (mass price)).sum

def Path.budget {g h} (price : ℕ → ℕ) : Path α g h → ℕ
  | .top l r _ => (l.map (mass price)).sum + (r.map (mass price)).sum
  | .up (h := h) l r _ outer =>
      outer.budget price + price (h+1) + (l.map (mass price)).sum + (r.map (mass price)).sum

theorem close_budget {g h} (p : Path α g h) (f : ℕ → ℕ) (t : Tree α g h) :
    (p.close t).budget f = p.budget f + mass f t := by
  induction p with
  | top => simp [Path.close,Root.budget,Path.budget]; omega
  | up l r degree outer ih =>
    let a : Tree α g (_+1) := ⟨l++t::r,by simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using degree⟩
    change (outer.close a).budget f = _
    rw [ih]
    simp [Path.budget,a,mass]; omega

private theorem halves_mass {g h} (cs : List (Tree α g h)) (full : cs.length = 2*g+1)
    (hg : 2 ≤ g) (f : ℕ → ℕ) :
    mass f (halves cs full hg).1 + mass f (halves cs full hg).2 =
      2*f (h+1) + (cs.map (mass f)).sum := by
  have eq : ((cs.take g).map (mass f)).sum + ((cs.drop g).map (mass f)).sum = (cs.map (mass f)).sum := by
    rw [←List.sum_append,←List.map_append,List.take_append_drop]
  simp only [halves,mass]
  omega

theorem insertPair_budget {g h} (hg : 2 ≤ g) (p : Path α g h) (a b : Tree α g h) (f : ℕ → ℕ) :
    let res := insertPair hg p a b
    p.budget f + mass f a + mass f b + (res.splitHeights.map f).sum ≤ res.tree.budget f := by
  induction p with
  | top l r deg =>
    rw [insertPair]; dsimp only; split
    · simp [Path.budget,Root.budget]; omega
    · rename_i overflow
      have n : (l++a::b::r).length = 2*g+1 := by simp at *; omega
      have eq := halves_mass (l++a::b::r) n hg f
      simp only [List.map_append,List.sum_append,List.map_cons,List.sum_cons] at eq
      simp [Path.budget,Root.budget]; omega
  | up l r deg outer ih =>
    rw [insertPair]; dsimp only; split
    · rename_i fits
      let cs : Tree α g (_+1) := ⟨l++a::b::r,by simp at *; omega,fits⟩
      change _ + _ + _ + 0 ≤ (outer.close cs).budget f
      rw [close_budget]; simp [cs,Path.budget,mass]; omega
    · have n : (l++a::b::r).length = 2*g+1 := by simp at *; omega
      have eq := halves_mass (l++a::b::r) n hg f
      have step := ih (halves _ n hg).1 (halves _ n hg).2
      simp only [List.map_append,List.sum_append,List.map_cons,List.sum_cons] at eq
      simp [Path.budget]; omega

theorem Insert.budget {g hg} {s t : Root α g} {splits} (call : Insert hg s t splits) (f : ℕ → ℕ) :
    s.budget f + (splits.map f).sum ≤ t.budget f := by
  cases call with
  | first => simp [Root.budget]
  | second | secondLeft => simp [Root.budget]
  | neighbor p x y right =>
    rw [close_budget p f (x : Tree α g 0)]
    cases right
    · have step := insertPair_budget hg p (y : Tree α g 0) x f
      simp only [mass] at step
      simp only [Bool.false_eq_true,↓reduceIte,mass]
      omega
    · have step := insertPair_budget hg p (x : Tree α g 0) y f
      simp only [mass] at step
      simp only [↓reduceIte,mass]
      omega
  | reuse => simp

theorem History.weighted_splits {g hg} {t : Root α g} {logs} (hist : History hg t logs) (f : ℕ → ℕ) :
    (logs.flatten.map f).sum ≤ t.budget f := by
  induction hist with
  | empty => simp
  | push before step ih =>
    have charged := step.budget f
    simp only [List.flatten_cons,List.map_append,List.sum_append]; omega

/-- Each child has a reserve in addition to the split prices already spent
below it. A full set of g such reserves pays the parent price and creates
the reserve required at its own level. -/
theorem mass_reserve {g} (price reserve : ℕ → ℕ) (unit : ℕ)
    (base : price 0 + reserve 0 ≤ unit)
    (pay : ∀ i, price (i+1) + reserve (i+1) ≤ g*reserve i)
    {h} (t : Tree α g h) : mass price t + reserve h ≤ (leaves t).length*unit := by
  induction h with
  | zero => change price 0 + reserve 0 ≤ 1*unit; simpa only [one_mul] using base
  | succ h ih =>
    have children (cs : List (Tree α g h)) :
        (cs.map (mass price)).sum + cs.length * reserve h ≤ (cs.flatMap leaves).length*unit := by
      induction cs with
      | nil => simp
      | cons c cs tail =>
        have head := ih c
        simp only [List.map_cons,List.sum_cons,List.length_cons,List.flatMap_cons,List.length_append,
          Nat.add_mul,Nat.one_mul]
        omega
    have funded := (pay h).trans (Nat.mul_le_mul_right (reserve h) t.property.1)
    have hs := children t.val
    change price (h+1) + _ + reserve (h+1) ≤ (t.val.flatMap leaves).length * unit
    omega

def splitPrice (g chunkSize : ℕ) : ℕ → ℕ
  | 0 => 0
  | 1 => 2*g*chunkSize
  | 2 => 4*g^2*chunkSize
  | 3 => 8*g^3*chunkSize
  | _+4 => g^4

def reserveAt (g c : ℕ) : ℕ → ℕ
  | 0 => 14*c+2
  | 1 => (12*c+2)*g
  | 2 => (8*c+2)*g^2
  | 3 => 2*g^3
  | _+4 => g^4

theorem split_reserve {g} (hg : 2 ≤ g) (c : ℕ) (i : ℕ) :
    splitPrice g c (i+1) + reserveAt g c (i+1) ≤ g*reserveAt g c i := by
  match i with
  | 0 | 1 | 2 | 3 => simp [splitPrice,reserveAt]; ring_nf; omega
  | i+4 =>
    change g^4+g^4 ≤ g*g^4
    simpa [two_mul] using Nat.mul_le_mul_right (g^4) hg

/-- At a split of height 1, 2 or 3 charge the full (2g)^i subtree
capacity times the maximum chunk size. Every higher split can instead
receive g^4 units. All split events together cost at most (14c+2)N,
including old root splits, where N is the final endpoint count. -/
theorem History.split_budget {g hg} {t : Root α g} {logs} (hist : History hg t logs) (c : ℕ) :
    (logs.flatten.map (splitPrice g c)).sum ≤ t.keys.length*(14*c+2) := by
  apply (hist.weighted_splits _).trans
  cases t with
  | empty => simp [Root.budget]
  | one => simp [Root.budget]
  | node cs arity =>
    change (cs.map (mass (splitPrice g c))).sum ≤ (cs.flatMap leaves).length * (14*c+2)
    clear hist arity
    induction cs with
    | nil => simp
    | cons a cs ih =>
      have funded := mass_reserve (splitPrice g c) (reserveAt g c) (14*c+2)
        (by simp [splitPrice,reserveAt]) (split_reserve hg c) a
      simp only [List.map_cons,List.sum_cons,List.flatMap_cons,List.length_append,Nat.add_mul]
      omega

end DCH.IntervalTree.BTree
