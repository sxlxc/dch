module

public import DCH.IntervalTree.DirectoryGrowth
import Mathlib.Tactic

/-! Endpoint trees represented by bounded-degree nodes with binary
comparison directories. The cached endpoints are read in constant time.
The list of stored keys and the node count are observers for the proof. -/

@[expose] public section
noncomputable section
namespace DCH.IntervalTree.BTree.Cached
open Cslib.Algorithms.Lean
open scoped Classical

@[reducible] def Tree : ℕ → Type
  | 0 => ℝ
  | h+1 => Store (Tree h)

def entry : (h : ℕ) → Tree h → Child (Tree h)
  | 0,t => ⟨t,t,t⟩
  | _+1,t => ⟨t,t.dir.low,t.dir.high⟩

@[simp] theorem entry_data (h : ℕ) (t : Tree h) : (entry h t).data = t := by cases h <;> rfl

def keys : (h : ℕ) → Tree h → List ℝ
  | 0,t => [t]
  | h+1,t => t.entries.flatMap (fun c => keys h c.data)

def nodes : (h : ℕ) → Tree h → ℕ
  | 0,_ => 1
  | h+1,t => 1+(t.entries.map (fun c => nodes h c.data)).sum

def Valid (g min : ℕ) : (h : ℕ) → Tree h → Prop
  | 0,_ => True
  | h+1,t => t.Valid min g ∧ ∀ c ∈ t.entries, c = entry h c.data ∧ Valid g g h c.data

structure Extrema (xs : List ℝ) (lo hi : ℝ) : Prop where
  first : lo ∈ xs
  last : hi ∈ xs
  bound : ∀ x ∈ xs, lo ≤ x ∧ x ≤ hi

theorem extrema {g min h : ℕ} {t : Tree h} (valid : Valid g min h t) :
    Extrema (keys h t) (entry h t).lo (entry h t).hi := by
  induction h generalizing min with
  | zero =>
    exact ⟨List.mem_singleton_self _,List.mem_singleton_self _,fun x hx => (List.mem_singleton.mp hx) ▸ ⟨le_rfl,le_rfl⟩⟩
  | succ h ih =>
    obtain ⟨vp,children⟩ := valid
    have atChild (c) (hc : c ∈ t.entries) : Extrema (keys h c.data) c.lo c.hi := by
      have ⟨eq,wf⟩ := children c hc
      have lo := congrArg Child.lo eq
      have hi := congrArg Child.hi eq
      rw [lo,hi]; exact ih wf
    obtain ⟨_,head,last⟩ := Directory.fields vp.fields
    have ne := t.dir.page.entries_nonempty
    let a := t.entries.head ne
    let b := t.entries.getLast ne
    have ha : a ∈ t.entries := List.head_mem ne
    have hb : b ∈ t.entries := List.getLast_mem ne
    change Extrema (t.entries.flatMap _) t.dir.low t.dir.high
    change t.dir.low = a.lo at head
    change t.dir.high = b.hi at last
    rw [head,last]
    refine ⟨List.mem_flatMap.mpr ⟨a,ha,(atChild a ha).first⟩,
      List.mem_flatMap.mpr ⟨b,hb,(atChild b hb).last⟩,?_⟩
    intro x hx
    obtain ⟨c,hc,mem⟩ := List.mem_flatMap.mp hx
    have ext := Page.extreme_children ne vp.widths vp.ordered c hc
    have bound := (atChild c hc).bound x mem
    exact ⟨ext.1.trans bound.1,bound.2.trans ext.2⟩

theorem key_order {g min h : ℕ} {t : Tree h} (valid : Valid g min h t) :
    (keys h t).Pairwise (· < ·) := by
  induction h generalizing min with
  | zero => exact List.pairwise_singleton _ _
  | succ h ih =>
    obtain ⟨vp,children⟩ := valid
    apply List.pairwise_flatMap.mpr
    refine ⟨fun c hc => ih (children c hc).2,?_⟩
    apply List.Pairwise.imp_of_mem _ vp.ordered
    intro a b ha hb gap x hx y hy
    obtain ⟨ae,av⟩ := children a ha
    obtain ⟨be,bv⟩ := children b hb
    have lhs := (extrema av).bound x hx
    have rhs := (extrema bv).bound y hy
    rw [congrArg Child.hi ae,congrArg Child.lo be] at gap
    exact lhs.2.trans_lt (gap.trans_le rhs.1)

theorem node_bounds {g h : ℕ} (hg : 2 ≤ g) (t : Tree h) (valid : Valid g g h t) :
    g^h ≤ (keys h t).length ∧ nodes h t+1 ≤ 2*(keys h t).length := by
  induction h with
  | zero => exact ⟨le_rfl,le_rfl⟩
  | succ h ih =>
    obtain ⟨vp,children⟩ := valid
    have agg (cs : List (Child (Tree h))) (all : ∀ c ∈ cs, Valid g g h c.data) :
        cs.length*g^h ≤ (cs.flatMap (fun c => keys h c.data)).length ∧
        (cs.map (fun c => nodes h c.data)).sum+cs.length ≤ 2*(cs.flatMap (fun c => keys h c.data)).length := by
      induction cs with
      | nil => simp
      | cons a cs tail =>
        obtain ⟨a₁,a₂⟩ := ih a.data (all a (by simp))
        obtain ⟨b₁,b₂⟩ := tail (fun c hc => all c (by simp [hc]))
        simp only [List.length_cons,List.flatMap_cons,List.length_append,List.map_cons,List.sum_cons,Nat.add_mul,
          Nat.one_mul,Nat.mul_add]; omega
    obtain ⟨weight,cost⟩ := agg t.entries (fun c hc => (children c hc).2)
    have lb : g ≤ t.entries.length := vp.count ▸ vp.lower
    refine ⟨?_,?_⟩
    · rw [pow_succ']
      exact (Nat.mul_le_mul_right _ lb).trans weight
    · change 1+_+1 ≤ 2*(t.entries.flatMap _).length
      omega

/-- Insert or reuse an endpoint. The child replacement may split the
current page. No call enumerates an unchanged sibling subtree. -/
def grow (g : ℕ) (x : ℝ) : (h : ℕ) → Tree h → TimeM ℕ (Growth (Tree h))
  | 0,k => if x = k then ⟨.one k,2⟩ else if x < k then ⟨.two x k,3⟩ else ⟨.two k x,3⟩
  | h+1,t =>
    let site := Directory.seek x t.dir []
    let child := grow g x h site.ret.entry.data
    let up := t.repair g site.ret (child.ret.map (entry h))
    ⟨up.ret,site.time+child.time+up.time+8⟩

end DCH.IntervalTree.BTree.Cached
