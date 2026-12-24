module

public import Mathlib.Data.Nat.Log
public import Mathlib.Data.Nat.Dist
public import Batteries.Data.List.Basic
import Mathlib.Tactic

/-! Finger search in level-linked trees with bounded arity. Every ascent looks
at a node and at most one same-level neighbor. Three fingers ascend together:
the requested finger and the two extreme leaves. All ranks occur only in the
representation proof. Runtime decisions compare stored keys. -/

@[expose] public section
namespace DCH.FingerTree

/-- Child fields of a (2,4)-tree node. -/
inductive Children (ι : Type*)
  | two (a b : ι)
  | three (a b c : ι)
  | four (a b c d : ι)

def Children.list {ι} : Children ι → List ι
  | .two a b => [a,b]
  | .three a b c => [a,b,c]
  | .four a b c d => [a,b,c,d]

/-- Physical pointer operations and cached boundary keys. At the root the
parent field is the root itself. `height` and ranks are separate ghost data. -/
structure Links (ι α : Type*) where
  low : ι → α
  high : ι → α
  parent : ι → ι
  prev : ι → Option ι
  next : ι → Option ι
  children : ι → Option (Children ι)

/-- A representation of contiguous leaf ranks by the pointers and cached
keys in a level-linked tree. The node width lower bound will be derived from
its actual children. -/
structure Layout {ι α : Type*} (t : Links ι α) where
  n : ℕ
  height : ι → ℕ
  rootHeight : ℕ
  start : ι → ℕ
  stop : ι → ℕ
  nonempty : ∀ u, start u < stop u
  bounded : ∀ u, stop u ≤ n
  hbound : ∀ u, height u ≤ rootHeight
  rootCovers : ∀ u, height u = rootHeight → start u = 0 ∧ stop u = n
  ascends : ∀ u, height u < rootHeight → height (t.parent u) = height u + 1
  contains : ∀ u, start (t.parent u) ≤ start u ∧ stop u ≤ stop (t.parent u)
  prev_none : ∀ u, t.prev u = none → start u = 0
  prev_some : ∀ u v, t.prev u = some v → height v = height u ∧ stop v = start u
  next_none : ∀ u, t.next u = none → stop u = n
  next_some : ∀ u v, t.next u = some v → height v = height u ∧ start v = stop u
  leaf : ∀ u, t.children u = none ↔ height u = 0
  leafWidth : ∀ u, height u = 0 → stop u = start u+1
  parentChild : ∀ u, height u < rootHeight → ∃ cs, t.children (t.parent u) = some cs ∧ u ∈ cs.list
  childrenHeight : ∀ u cs, t.children u = some cs → ∀ v ∈ cs.list, height v+1 = height u
  childrenStart : ∀ u cs, t.children u = some cs → (cs.list.map start).head? = some (start u)
  childrenStop : ∀ u cs, t.children u = some cs → (cs.list.map stop).getLast? = some (stop u)
  childrenJoin : ∀ u cs, t.children u = some cs → cs.list.IsChain (fun a b => stop a = start b)

namespace Layout
variable {ι α : Type*} {t : Links ι α}

theorem width (L : Layout t) (u : ι) : 2^(L.height u) ≤ L.stop u-L.start u := by
  cases hc : t.children u with
  | none => rw [(L.leaf u).mp hc,pow_zero,L.leafWidth u ((L.leaf u).mp hc)]; omega
  | some c =>
    have hheight := L.childrenHeight u c hc
    have hs := L.childrenStart u c hc
    have he := L.childrenStop u c hc
    have hj := L.childrenJoin u c hc
    have childWidth (v : ι) (hv : v ∈ c.list) :
        2^(L.height v) ≤ L.stop v-L.start v := width L v
    cases c with
    | two a b =>
      have ha := childWidth a (by simp [Children.list])
      have hb := childWidth b (by simp [Children.list])
      have ht := hheight a (by simp [Children.list])
      have ht' := hheight b (by simp [Children.list])
      have eq : L.height b = L.height a := by omega
      simp [Children.list,List.isChain_cons_cons] at hs he hj
      rw [← ht,pow_succ]
      rw [eq] at hb
      have := L.nonempty a
      have := L.nonempty b
      omega
    | three a b c =>
      have ha := childWidth a (by simp [Children.list])
      have hb := childWidth b (by simp [Children.list])
      have ht := hheight a (by simp [Children.list])
      have ht' := hheight b (by simp [Children.list])
      have eq : L.height b = L.height a := by omega
      simp [Children.list,List.isChain_cons_cons] at hs he hj
      rw [← ht,pow_succ]
      rw [eq] at hb
      have := L.nonempty a
      have := L.nonempty b
      have := L.nonempty c
      omega
    | four a b c d =>
      have ha := childWidth a (by simp [Children.list])
      have hb := childWidth b (by simp [Children.list])
      have ht := hheight a (by simp [Children.list])
      have ht' := hheight b (by simp [Children.list])
      have eq : L.height b = L.height a := by omega
      simp [Children.list,List.isChain_cons_cons] at hs he hj
      rw [← ht,pow_succ]
      rw [eq] at hb
      have := L.nonempty a
      have := L.nonempty b
      have := L.nonempty c
      have := L.nonempty d
      omega
termination_by L.height u
decreasing_by have := L.childrenHeight u c hc v hv; omega

/-- At a non-root extreme node, its parent also includes a second child.
The extreme horizontal interval grows strictly upon every ascent. -/
theorem extreme_growth (L : Layout t) (u : ι) (hh : L.height u < L.rootHeight) :
    (L.start u = 0 → L.stop u < L.stop (t.parent u)) ∧
    (L.stop u = L.n → L.start (t.parent u) < L.start u) := by
  obtain ⟨cs,hc,hu⟩ := L.parentChild u hh
  have hs := L.childrenStart _ _ hc
  have he := L.childrenStop _ _ hc
  have hj := L.childrenJoin _ _ hc
  cases cs with
  | two a b =>
    have ha := L.nonempty a
    have hb := L.nonempty b
    have hba := L.bounded a
    have hbb := L.bounded b
    simp [Children.list] at hu hs he hj
    rcases hu with rfl|rfl <;> constructor <;> intro h <;> omega
  | three a b c =>
    have ha := L.nonempty a
    have hb := L.nonempty b
    have hc := L.nonempty c
    have hba := L.bounded a
    have hbb := L.bounded b
    have hbc := L.bounded c
    simp [Children.list] at hu hs he hj
    rcases hu with rfl|rfl|rfl <;> constructor <;> intro h <;> omega
  | four a b c d =>
    have ha := L.nonempty a
    have hb := L.nonempty b
    have hc := L.nonempty c
    have hd := L.nonempty d
    have hba := L.bounded a
    have hbb := L.bounded b
    have hbc := L.bounded c
    have hbd := L.bounded d
    simp [Children.list] at hu hs he hj
    rcases hu with rfl|rfl|rfl|rfl <;> constructor <;> intro h <;> omega

/-- Search for an existing key. A sorted tree stores the first and last key
of its rank interval in every node. -/
structure Key [LinearOrder α] (L : Layout t) (key : α) (y : ℕ) : Prop where
  real : y < L.n
  before : ∀ u, key < t.low u ↔ y < L.start u
  after : ∀ u, t.high u < key ↔ L.stop u ≤ y

def Covers (L : Layout t) (u : ι) (i : ℕ) : Prop := L.start u ≤ i ∧ i < L.stop u

end Layout

namespace Links
variable {ι α : Type*} [LinearOrder α] (t : Links ι α)

/-- Inspect the current interval. When it misses, try the immediate
neighbor on that side. -/
def nearby (u : ι) (key : α) : Option ι :=
  if key < t.low u then do
    let v ← t.prev u
    if key < t.low v then none else some v
  else if t.high u < key then do
    let v ← t.next u
    if t.high v < key then none else some v
  else some u

theorem nearby_hit {L : Layout t} {key : α} {y} (h : L.Key key y) {u v}
    (he : t.nearby u key = some v) : L.height v = L.height u ∧ L.Covers v y := by
  unfold nearby at he
  split at he
  next hleft =>
    cases hh : t.prev u with
    | none => simp [hh] at he
    | some w =>
      simp [hh] at he
      obtain ⟨hw,rfl⟩ := he
      have hd := L.prev_some u w hh
      exact ⟨hd.1,le_of_not_gt (fun z => hw.not_gt ((h.before w).mpr z)),by
        rw [hd.2]; exact (h.before u).mp hleft⟩
  next hleft =>
    split at he
    next hright =>
      cases hh : t.next u with
      | none => simp [hh] at he
      | some w =>
        simp [hh] at he
        obtain ⟨hw,rfl⟩ := he
        have hd := L.next_some u w hh
        exact ⟨hd.1,by rw [hd.2]; exact (h.after u).mp hright,
          lt_of_not_ge (fun z => hw.not_gt ((h.after w).mpr z))⟩
    next hright =>
      cases he
      exact ⟨rfl,le_of_not_gt (fun z => hleft ((h.before u).mpr z)),
        lt_of_not_ge (fun z => hright ((h.after u).mpr z))⟩

/-- A failed probe has an entire neighbor of this height between origin and
target, yielding exponential progress in rank distance. -/
theorem nearby_miss {L : Layout t} {key : α} {y x} (h : L.Key key y) {u}
    (hx : L.Covers u x) (he : t.nearby u key = none) :
    2^(L.height u) ≤ Nat.dist x y := by
  obtain ⟨hl,hr⟩ := hx
  unfold nearby at he
  split at he
  next hleft =>
    have hly := (h.before u).mp hleft
    cases hh : t.prev u with
    | none => have := L.prev_none u hh; omega
    | some v =>
      simp [hh] at he
      have hy := (h.before v).mp he
      obtain ⟨hhv,hs⟩ := L.prev_some u v hh
      have hw := L.width v
      rw [hhv] at hw
      unfold Nat.dist
      omega
  next =>
    split at he
    next hright =>
      have hry := (h.after u).mp hright
      cases hh : t.next u with
      | none => have := L.next_none u hh; have := h.real; omega
      | some v =>
        simp [hh] at he
        have hy := (h.after v).mp he
        obtain ⟨hhv,hs⟩ := L.next_some u v hh
        have hw := L.width v
        rw [hhv] at hw
        unfold Nat.dist
        omega
    next => contradiction

end Links
end DCH.FingerTree
