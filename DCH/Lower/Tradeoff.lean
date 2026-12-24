module

public import DCH.Columns.Tree
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Nat.Log
public import Mathlib.Data.Set.Finite.Basic
import all Batteries.Recycling.RBTree.Basic
import all Batteries.Recycling.RBTree.Depth
import Mathlib.Tactic

/-! Section 11.1 at fixed capacity. The active red-black tree accepts a
batch of at most s insertions. Completed trees are linked at the front
of a list. The predecessor query searches each tree and combines the
answers. Costs count visited tree and list records. -/

@[expose] public section
noncomputable section
namespace DCH.Lower.Tradeoff

open RBTree RBNode

abbrev Tree := RBNode ℝ

def keys (t : Tree) : Finset ℝ := t.toList.toFinset

private theorem key_count (t : Tree) (wf : t.WF compare) : t.size = (keys t).card := by
  rw [keys, List.toFinset_card_of_nodup, RBNode.size_eq]
  exact wf.out.1.toList_sorted.imp (fun {a b} h => (compare_lt_iff_lt.mp h.1).ne)

private theorem add_keys (x : ℝ) (t : Tree) (wf : t.WF compare) :
    keys (t.insert compare x) = insert x (keys t) := by
  ext p
  obtain ⟨_,_,bal⟩ := wf.out.2
  simp only [keys,List.mem_toFinset,mem_toList,Finset.mem_insert,mem_insert bal wf.out.1]
  have he (h : t.find? (compare x) = some p) : x = p :=
    compare_eq_iff_eq.mp (find?_some_eq_eq (Option.mem_def.mpr h))
  grind

/-- The answer is an attained greatest element of the allowable keys, or
none when the range is empty. -/
def Predecessor (S : Set ℝ) (q : ℝ) (r : Option ℝ) : Prop :=
  (∀ a ∈ r, a ∈ S ∧ a ≤ q) ∧ ∀ a ∈ S, a ≤ q → ∃ b ∈ r, a ≤ b

/-- The Batteries lower-bound search, instrumented at recursive visits. -/
def seek (q : ℝ) : Tree → Option ℝ → Option ℝ × ℕ
  | .nil, best => (best,1)
  | .node _ l x r, best =>
    match compare q x with
    | .eq => (some x,1)
    | .lt => let (b,c) := seek q l best; (b,c+1)
    | .gt => let (b,c) := seek q r (some x); (b,c+1)

private theorem seek_sim (t : Tree) (q : ℝ) (b : Option ℝ) :
    (seek q t b).1 = t.lowerBound? (compare q) b ∧ (seek q t b).2 ≤ t.depth+1 := by
  induction t generalizing b with
  | nil => exact ⟨rfl,le_rfl⟩
  | node c l x r il ir =>
    have hl := (il b).2
    have hr := (ir (some x)).2
    cases e : compare q x <;> simp [seek,RBNode.lowerBound?,e,depth,(il b).1,(ir (some x)).1] <;>
      omega

theorem seek_correct (t : Tree) (wf : t.WF compare) (q : ℝ) :
    Predecessor (keys t : Set ℝ) q (seek q t none).1 ∧
      (seek q t none).2 ≤ 2*(t.size+1).log2+1 := by
  obtain ⟨he,hc⟩ := seek_sim t q none
  rw [he]
  refine ⟨⟨?_,?_⟩,hc.trans (Nat.add_le_add_right wf.depth_bound 1)⟩
  · intro a ha
    refine ⟨by simpa [keys] using lowerBound?_mem ha,?_⟩
    exact le_of_not_gt fun h => lowerBound?_le ha (compare_lt_iff_lt.mpr h)
  · intro a ha hq
    have hmem : a ∈ t := by simpa [keys] using ha
    have hc : compare q a ≠ .lt := fun e => (compare_lt_iff_lt.mp e).not_ge hq
    obtain ⟨b,hb⟩ := (wf.out.1.lowerBound?_exists (cut := compare q)).2 ⟨a,hmem,hc⟩
    refine ⟨b,hb,le_of_not_gt fun h => ?_⟩
    exact hc ((wf.out.1.lowerBound?_lt hb hmem).1 (compare_lt_iff_lt.mpr h))

def combine : Option ℝ → Option ℝ → Option ℝ
  | none, t | t, none => t
  | some a, some b => some (max a b)

private theorem combine_spec {S T : Set ℝ} {q : ℝ} {a b : Option ℝ}
    (ha : Predecessor S q a) (hb : Predecessor T q b) :
    Predecessor (S ∪ T) q (combine a b) := by
  cases a <;> cases b <;> simp_all [Predecessor,combine,Set.mem_union,le_max_iff]
  all_goals grind

structure Store where
  active : Tree
  used : ℕ
  full : List Tree

def empty : Store := ⟨.nil,0,[]⟩

def allKeys : List Tree → Finset ℝ
  | [] => ∅
  | t::ts => keys t ∪ allKeys ts

def Store.contents (d : Store) := keys d.active ∪ allKeys d.full

/-- Counts insertions into each tree. Repeated keys are allowed and remain
idempotent in the represented set. -/
def Packed (s n : ℕ) (d : Store) : Prop :=
  d.used < s ∧ n = d.full.length*s+d.used ∧
  d.active.WF compare ∧ d.active.size ≤ d.used ∧
  ∀ t ∈ d.full, t.WF compare ∧ t.size ≤ s

theorem empty_packed {s : ℕ} (hs : 0 < s) : Packed s 0 empty :=
  ⟨hs,by simp [empty],.mk trivial .nil,Nat.le_refl _,by simp [empty]⟩

/-- A completed tree is prepended in constant time. The cached counter
avoids computing the size of a tree during an insertion. -/
def insertKey (s : ℕ) (x : ℝ) (d : Store) : Store × ℕ :=
  let (u,c) := Columns.Tree.insert compare x d.active
  if d.used+1 = s then (⟨.nil,0,u::d.full⟩,c+4)
  else (⟨u,d.used+1,d.full⟩,c+3)

private theorem log_mono {a b : ℕ} (h : a ≤ b) : a.log2 ≤ b.log2 := by
  simpa [Nat.log2_eq_log_two] using Nat.log_mono_right (b := 2) h

theorem insert_correct {s n : ℕ} {d : Store} (hd : Packed s n d) (x : ℝ) :
    let (e,c) := insertKey s x d
    Packed s (n+1) e ∧ e.contents = insert x d.contents ∧ c ≤ 2*(s+1).log2+6 := by
  obtain ⟨hu,hn,wf,hsize,hfull⟩ := hd
  obtain ⟨he,hc⟩ := Columns.Tree.insert_spec compare x d.active
  let u := (Columns.Tree.insert compare x d.active).1
  have huwf : u.WF compare := by rw [show u = _ from he]; exact wf.insert
  have hkeys : keys u = insert x (keys d.active) := by rw [show u = _ from he]; exact add_keys x d.active wf
  have hsz : u.size ≤ d.used+1 := by
    rw [key_count u huwf,hkeys]
    apply (Finset.card_insert_le ..).trans
    rw [←key_count _ wf]
    omega
  have hlog := log_mono (show d.active.size+1 ≤ s+1 by omega)
  have hdep := wf.depth_bound
  let c := (Columns.Tree.insert compare x d.active).2
  have cc : c ≤ 2*(s+1).log2+2 := by dsimp [c]; omega
  by_cases fills : d.used+1 = s
  · have eqn : insertKey s x d = (⟨.nil,0,u::d.full⟩,c+4) := by simp [insertKey,fills,c,u]
    rw [eqn]
    refine ⟨⟨show 0 < s by omega,?_,.mk trivial .nil,le_rfl,?_⟩,?_,by omega⟩
    · change n+1 = (d.full.length+1)*s+0
      rw [Nat.add_mul]; omega
    · intro t ht
      rcases List.mem_cons.mp ht with rfl|ht
      · exact ⟨huwf,hsz.trans fills.le⟩
      · exact hfull t ht
    · change keys .nil ∪ (keys u ∪ _) = _
      rw [show keys .nil = ∅ from rfl,Finset.empty_union,hkeys,Finset.insert_union]; rfl
  · have eqn : insertKey s x d = (⟨u,d.used+1,d.full⟩,c+3) := by simp [insertKey,fills,c,u]
    rw [eqn]
    exact ⟨⟨show d.used+1 < s by omega,show n+1 = d.full.length*s+(d.used+1) by omega,
      huwf,hsz,hfull⟩,show keys u ∪ _ = _ by rw [hkeys,Finset.insert_union]; rfl,by omega⟩

def queryTrees (q : ℝ) : List Tree → Option ℝ × ℕ
  | [] => (none,1)
  | t::ts =>
    let (a,c) := seek q t none
    let (b,e) := queryTrees q ts
    (combine a b,c+e+2)

theorem queryTrees_spec {s : ℕ} (ts : List Tree) (h : ∀ t ∈ ts, t.WF compare ∧ t.size ≤ s)
    (q : ℝ) : Predecessor (allKeys ts : Set ℝ) q (queryTrees q ts).1 ∧
      (queryTrees q ts).2 ≤ ts.length*(2*(s+1).log2+3)+1 := by
  induction ts with
  | nil => simp [Predecessor,allKeys,queryTrees]
  | cons t ts ih =>
    obtain ⟨wf,hs⟩ := h t (by simp)
    obtain ⟨ha,hc⟩ := seek_correct t wf q
    obtain ⟨hb,he⟩ := ih (by intro t ht; exact h t (by simp [ht]))
    have hl := log_mono (Nat.add_le_add_right hs 1)
    refine ⟨?_,?_⟩
    · simpa [queryTrees,allKeys] using combine_spec ha hb
    · simp only [queryTrees,List.length_cons,Nat.add_mul,Nat.one_mul]
      omega

def predecessor (q : ℝ) (d : Store) := queryTrees q (d.active::d.full)

theorem predecessor_correct {s n : ℕ} {d : Store} (hd : Packed s n d) (q : ℝ) :
    Predecessor (d.contents : Set ℝ) q (predecessor q d).1 ∧
      (predecessor q d).2 ≤ (n/s+1)*(2*(s+1).log2+3)+1 := by
  obtain ⟨hu,hn,wf,hsize,hfull⟩ := hd
  have hcount : n/s = d.full.length := by rw [hn,Nat.mul_comm d.full.length,Nat.mul_add_div (by omega),Nat.div_eq_of_lt hu,Nat.add_zero]
  rw [hcount]
  apply queryTrees_spec
  intro t ht
  rcases List.mem_cons.mp ht with rfl|ht
  · exact ⟨wf,by omega⟩
  · exact hfull t ht

end DCH.Lower.Tradeoff
