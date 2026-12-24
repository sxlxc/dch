module

public import DCH.FingerTree.Search
import Mathlib.Tactic

/-! Search for an existing key starting at an arbitrary finger and the two
endpoint fingers. The node examined at the first successful level is descended
using at most three separator comparisons per level. -/

@[expose] public section
namespace DCH.FingerTree.Links
variable {ι α : Type*} [LinearOrder α] (t : Links ι α)

def choose (key : α) : Children ι → ι
  | .two a b => if t.high a < key then b else a
  | .three a b c => if t.high a < key then (if t.high b < key then c else b) else a
  | .four a b c d => if t.high a < key then
      (if t.high b < key then (if t.high c < key then d else c) else b) else a

theorem choose_spec {L : Layout t} {key : α} {y} (h : L.Key key y)
    {u cs} (hc : t.children u = some cs) (hy : L.Covers u y) :
    L.height (t.choose key cs)+1 = L.height u ∧ L.Covers (t.choose key cs) y := by
  obtain ⟨hl,hr⟩ := hy
  have hs := L.childrenStart u cs hc
  have he := L.childrenStop u cs hc
  have hj := L.childrenJoin u cs hc
  have hd := L.childrenHeight u cs hc
  cases cs <;>
    simp [Children.list] at hs he hj hd <;>
    simp only [choose] <;> (repeat' split) <;>
    simp_all [Layout.Covers,h.after]

/-- One iteration reads a child record and compares at most three keys. -/
def descend (key : α) : ℕ → ι → ι × ℕ
  | 0, u => (u,0)
  | fuel+1, u => match t.children u with
    | none => (u,1)
    | some cs =>
      let r := descend key fuel (t.choose key cs)
      (r.1,r.2+1)

theorem descend_spec {L : Layout t} {key : α} {y} (h : L.Key key y)
    (fuel u) (hf : L.height u < fuel) (hy : L.Covers u y) :
    let r := t.descend key fuel u
    L.start r.1 = y ∧ L.height r.1 = 0 ∧ r.2 = L.height u+1 := by
  induction fuel generalizing u with
  | zero => omega
  | succ fuel ih =>
    cases hc : t.children u with
    | none =>
      have hh := (L.leaf u).mp hc
      have hw := L.leafWidth u hh
      obtain ⟨hl,hr⟩ := hy
      simp [descend,hc,hh]
      omega
    | some cs =>
      obtain ⟨hh,hy'⟩ := t.choose_spec h hc hy
      obtain ⟨ha,hb,hn⟩ := ih (t.choose key cs) (by omega) hy'
      simp [descend,hc,ha,hb,hn,hh]

structure Fingers (ι : Type*) where
  finger : ι
  left : ι
  right : ι

def parents (f : Fingers ι) : Fingers ι :=
  ⟨t.parent f.finger,t.parent f.left,t.parent f.right⟩

def probe (key : α) (f : Fingers ι) : Option ι :=
  (t.nearby f.finger key).orElse (fun _ => (t.nearby f.left key).orElse (fun _ => t.nearby f.right key))

def climb (key : α) : ℕ → Fingers ι → ι × ℕ
  | 0, f => (f.finger,0)
  | fuel+1, f => match t.probe key f with
    | some v => (v,1)
    | none =>
      let r := climb key fuel (t.parents f)
      (r.1,r.2+1)

structure Aligned (L : Layout t) (f : Fingers ι) (x d : ℕ) : Prop where
  first : L.Covers f.left 0
  last : L.Covers f.right (L.n-1)
  origin : L.Covers f.finger x
  rootLevel : L.height f.finger = d
  firstLevel : L.height f.left = d
  lastLevel : L.height f.right = d

def distance (n x y : ℕ) := min (Nat.dist x y) (min y (n-1-y))

theorem probe_hit {L : Layout t} {key : α} {y} (h : L.Key key y)
    {x d f} (hf : Aligned t L f x d) {v} (he : t.probe key f = some v) :
    L.height v = d ∧ L.Covers v y := by
  unfold probe at he
  cases ho : t.nearby f.finger key with
  | some s =>
    simp [ho] at he
    subst v
    obtain ⟨hd,hy⟩ := t.nearby_hit h ho
    exact ⟨hd.trans hf.rootLevel,hy⟩
  | none =>
    cases hl : t.nearby f.left key with
    | some s =>
      simp [ho,hl] at he
      subst v
      obtain ⟨hd,hy⟩ := t.nearby_hit h hl
      exact ⟨hd.trans hf.firstLevel,hy⟩
    | none =>
      simp [ho,hl] at he
      obtain ⟨hd,hy⟩ := t.nearby_hit h he
      exact ⟨hd.trans hf.lastLevel,hy⟩

theorem probe_miss {L : Layout t} {key : α} {y} (h : L.Key key y)
    {x d f} (hf : Aligned t L f x d) (he : t.probe key f = none) :
    2^d ≤ distance L.n x y ∧ d < L.rootHeight := by
  have hz : t.nearby f.finger key = none ∧ t.nearby f.left key = none ∧
      t.nearby f.right key = none := by
    cases ha : t.nearby f.finger key <;> cases hb : t.nearby f.left key <;>
      simp_all [probe]
  obtain ⟨ha,hb,hc⟩ := hz
  have ho := t.nearby_miss h hf.origin ha
  have hl := t.nearby_miss h hf.first hb
  have hr := t.nearby_miss h hf.last hc
  rw [hf.rootLevel] at ho
  rw [hf.firstLevel,Nat.dist_zero_left] at hl
  rw [hf.lastLevel,Nat.dist_eq_sub_of_le_right (by have := h.real; omega)] at hr
  refine ⟨le_min ho (le_min hl hr),?_⟩
  have hle := (hf.rootLevel ▸ L.hbound f.finger : d ≤ L.rootHeight)
  by_contra! hn
  have eq : L.height f.finger = L.rootHeight := by rw [hf.rootLevel]; omega
  obtain ⟨hstart,hstop⟩ := L.rootCovers _ eq
  have hl' : ¬ key < t.low f.finger := by rw [h.before,hstart]; omega
  have hr' : ¬ t.high f.finger < key := by rw [h.after,hstop]; have := h.real; omega
  simp [nearby,hl',hr'] at ha

omit [LinearOrder α] in
theorem Aligned.ascend {L : Layout t} {x d f} (hf : Aligned t L f x d) (hd : d < L.rootHeight) :
    Aligned t L (t.parents f) x (d+1) := by
  have move (u : ι) (a : ℕ) (hu : L.Covers u a) : L.Covers (t.parent u) a :=
    ⟨(L.contains u).1.trans hu.1,hu.2.trans_le (L.contains u).2⟩
  have higher (u : ι) (hu : L.height u = d) : L.height (t.parent u) = d+1 := by
    rw [L.ascends u (hu ▸ hd),hu]
  exact ⟨move _ _ hf.first,move _ _ hf.last,move _ _ hf.origin,
    higher _ hf.rootLevel,higher _ hf.firstLevel,higher _ hf.lastLevel⟩

/-- A full failed level has exposed at least 2^d items in each of the three
candidate rank distances. Only actually failed levels contribute this charge. -/
theorem climb_spec {L : Layout t} {key : α} {y} (h : L.Key key y)
    (fuel f x d) (hf : Aligned t L f x d) (hroom : L.rootHeight < fuel+d)
    (hstart : d ≤ (distance L.n x y).log2+1) :
    let r := t.climb key fuel f
    L.Covers r.1 y ∧ L.height r.1 + 1 = r.2 + d ∧ L.height r.1 ≤ (distance L.n x y).log2+1 := by
  induction fuel generalizing d f with
  | zero =>
    have := L.hbound f.finger
    rw [hf.rootLevel] at this
    omega
  | succ fuel ih =>
    cases he : t.probe key f with
    | some v =>
      obtain ⟨hd,hy⟩ := t.probe_hit h hf he
      simpa [climb,he,hd,Nat.add_comm] using And.intro hy hstart
    | none =>
      obtain ⟨hw,hd⟩ := t.probe_miss h hf he
      have hpos : 0 < 2^d := by positivity
      have hl := (Nat.le_log2 (by omega : distance L.n x y ≠ 0)).mpr hw
      obtain ⟨hy,hn,hb⟩ := ih (t.parents f) (d+1) (hf.ascend t hd) (by omega) (by omega)
      simp only [climb,he]
      exact ⟨hy,by omega,hb⟩

/-- The height bound is a single cached tree attribute (or a fuel bound).
Every loop iteration performs a bounded number of field reads and comparisons. -/
def search (key : α) (height : ℕ) (f : Fingers ι) : ι × ℕ :=
  let a := t.climb key (height+1) f
  let b := t.descend key (height+1) a.1
  (b.1,a.2+b.2)

/-- Finger-search clause of Theorem 20 for any represented level-linked
(2,4)-tree. Returns the target leaf with an explicit bound on loop iterations. -/
theorem search_bound {L : Layout t} {key : α} {x y} (h : L.Key key y)
    {f : Fingers ι} (hf : Aligned t L f x 0) :
    let r := t.search key L.rootHeight f
    L.start r.1 = y ∧ L.height r.1 = 0 ∧ r.2 ≤ 2*(distance L.n x y).log2+4 := by
  let a := t.climb key (L.rootHeight+1) f
  obtain ⟨hy,hcount,hlog⟩ := t.climb_spec h (L.rootHeight+1) f x 0 hf (by omega) (by omega)
  change L.Covers a.1 y at hy
  change L.height a.1 + 1 = a.2 + 0 at hcount
  change L.height a.1 ≤ _ at hlog
  obtain ⟨hr,hh,hb⟩ := t.descend_spec h (L.rootHeight+1) a.1
    (by have := L.hbound a.1; omega) hy
  exact ⟨hr,hh,by change a.2 + (t.descend key (L.rootHeight+1) a.1).2 ≤ _; omega⟩

end DCH.FingerTree.Links
