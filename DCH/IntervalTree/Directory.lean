module

public import DCH.IntervalTree.PageOrder
import Mathlib.Tactic

/-! Routing directories in an endpoint B-tree. Each child descriptor caches
its two extreme keys. A left-to-right pairing pass builds a binary directory
in linear total work, using no random access or integer division. -/

@[expose] public section
noncomputable section
namespace DCH.IntervalTree.BTree

open Cslib.Algorithms.Lean

structure Child (α : Type*) where
  data : α
  lo : ℝ
  hi : ℝ

inductive Directory (α : Type*)
  | tip (v : Child α)
  | fork (lo hi cut : ℝ) (left right : Directory α)

namespace Directory
variable {α : Type*}

def low : Directory α → ℝ
  | .tip v => v.lo
  | .fork a _ _ _ _ => a

def high : Directory α → ℝ
  | .tip v => v.hi
  | .fork _ b _ _ _ => b

def link (l r : Directory α) : Directory α :=
  .fork l.low r.high ((l.high+r.low)/2) l r

/-- The ordinary routing page represented by these cached records. -/
def page : Directory α → Page ℝ (Child α)
  | .tip v => .tip v
  | .fork _ _ k l r => .fork k l.page r.page

def CorrectFields (p : Directory α) : Prop :=
  p.page.Divides Child.lo Child.hi ∧ p.low = (p.page.entries.head p.page.entries_nonempty).lo ∧
  p.high = (p.page.entries.getLast p.page.entries_nonempty).hi

def WellFormed : Directory α → Prop
  | .tip e => CorrectFields (.tip e)
  | p@(.fork _ _ _ l r) => CorrectFields p ∧ l.WellFormed ∧ r.WellFormed

theorem fields {p : Directory α} (wf : p.WellFormed) : p.CorrectFields := by
  cases p with
  | tip => exact wf
  | fork => exact wf.1

theorem wf_link {l r : Directory α} (hl : l.WellFormed) (hr : r.WellFormed)
    (ord : (l.page.entries++r.page.entries).Pairwise (fun a b => a.hi < b.lo))
    (width : ∀ a ∈ l.page.entries++r.page.entries, a.lo ≤ a.hi) : (link l r).WellFormed := by
  obtain ⟨ol,orr,between⟩ := List.pairwise_append.mp ord
  have lle := Page.extreme_children l.page.entries_nonempty (fun a ha => width a (List.mem_append_left _ ha)) ol
  have rle := Page.extreme_children r.page.entries_nonempty (fun a ha => width a (List.mem_append_right _ ha)) orr
  have gap := between _ (List.getLast_mem l.page.entries_nonempty) _ (List.head_mem r.page.entries_nonempty)
  refine ⟨⟨⟨?_,?_,(fields hl).1,(fields hr).1⟩,?_,?_⟩,hl,hr⟩
  · intro a ha
    change a.hi < (l.high+r.low)/2
    rw [(fields hl).2.2,(fields hr).2.1]
    linarith [(lle a ha).2]
  · intro a ha
    change (l.high+r.low)/2 < a.lo
    rw [(fields hl).2.2,(fields hr).2.1]
    linarith [(rle a ha).1]
  · simpa [link,low,page,Page.entries,List.head_append_of_ne_nil l.page.entries_nonempty] using (fields hl).2.1
  · simpa [link,high,page,Page.entries,List.getLast_append_of_ne_nil _ r.page.entries_nonempty] using (fields hr).2.2

/-- Merge adjacent directory roots without inspecting subtrees. -/
def pairs : List (Directory α) → TimeM ℕ (List (Directory α))
  | [] => ⟨[],1⟩
  | [a] => ⟨[a],1⟩
  | a::b::xs =>
    let rest := pairs xs
    ⟨link a b :: rest.ret,rest.time+6⟩

def children (ps : List (Directory α)) := ps.flatMap (fun p => p.page.entries)

theorem pairs_spec (ps : List (Directory α)) :
    children (pairs ps).ret = children ps ∧ (pairs ps).ret.length = (ps.length+1)/2 ∧
      (pairs ps).time ≤ 3*ps.length+1 := by
  induction ps using pairs.induct with
  | case1 => simp [pairs,children]
  | case2 a => simp [pairs,children]
  | case3 a b xs ih =>
    obtain ⟨entries,count,cost⟩ := ih
    simp only [pairs,children,List.flatMap_cons,link,page,Page.entries,List.length_cons] at *
    exact ⟨by simp [List.append_assoc,entries],by omega,by omega⟩

private theorem pairs_wf (ps : List (Directory α)) (wf : ∀ p ∈ ps, p.WellFormed)
    (ord : (children ps).Pairwise (fun a b => a.hi < b.lo))
    (width : ∀ a ∈ children ps, a.lo ≤ a.hi) :
    ∀ p ∈ (pairs ps).ret, p.WellFormed := by
  induction ps using pairs.induct with
  | case1 => simp [pairs]
  | case2 a => exact wf
  | case3 a b xs ih =>
    have eq : children (a::b::xs) = (a.page.entries++b.page.entries)++children xs := by simp [children]
    rw [eq] at ord width
    intro p hp
    rcases List.mem_cons.mp hp with rfl|tail
    · exact wf_link (wf _ (by simp)) (wf _ (by simp)) (List.pairwise_append.mp ord).1
        (fun a ha => width a (List.mem_append_left _ ha))
    · apply ih (by intro t ht; exact wf t (by simp [ht])) (List.pairwise_append.mp ord).2.1
        (fun a ha => width a (List.mem_append_right _ ha)) p tail

private theorem pairs_height (ps : List (Directory α)) (h : ℕ)
    (height : ∀ p ∈ ps, p.page.height ≤ h) :
    ∀ p ∈ (pairs ps).ret, p.page.height ≤ h+1 := by
  induction ps using pairs.induct with
  | case1 => simp [pairs]
  | case2 a => intro p hp; exact (height p hp).trans (Nat.le_succ _)
  | case3 a b xs ih =>
    intro p hp
    rcases List.mem_cons.mp hp with rfl|tail
    · have hl := height a (by simp)
      have hr := height b (by simp)
      change 1+max a.page.height b.page.height ≤ h+1
      omega
    · exact ih (fun p hp => height p (by simp [hp])) p tail

/-- There is one scan per level. The length halves after each scan. -/
def collapse (fallback : Directory α) (ps : List (Directory α)) : TimeM ℕ (Directory α) :=
  match ps with
  | [] => ⟨fallback,1⟩
  | [p] => ⟨p,1⟩
  | a::b::xs =>
    let pass := pairs (a::b::xs)
    let out := collapse fallback pass.ret
    ⟨out.ret,pass.time+out.time+1⟩
termination_by ps.length
decreasing_by have hh := (pairs_spec (a::b::xs)).2.1; simp only [List.length_cons] at *; omega

theorem collapse_spec (fallback : Directory α) (ps : List (Directory α)) (ne : ps ≠ [])
    (wf : ∀ p ∈ ps, p.WellFormed) (ord : (children ps).Pairwise (fun a b => a.hi < b.lo))
    (width : ∀ a ∈ children ps, a.lo ≤ a.hi)
    (h d : ℕ) (heights : ∀ p ∈ ps, p.page.height ≤ h) (fit : ps.length ≤ 2^d) :
    let out := collapse fallback ps
    out.ret.page.entries = children ps ∧ out.ret.WellFormed ∧
      out.ret.page.height ≤ h+d ∧ out.time ≤ 12*ps.length-1 := by
  induction d generalizing h ps with
  | zero =>
    have one : ps.length = 1 := by rw [pow_zero] at fit; have := List.length_pos_iff.mpr ne; omega
    obtain ⟨p,rfl⟩ := List.length_eq_one_iff.mp one
    simpa [collapse,children] using And.intro (wf p (by simp)) (heights p (by simp))
  | succ d ih =>
    cases ps with
    | nil => contradiction
    | cons a rest =>
      cases rest with
      | nil =>
        simp [collapse,children,wf a (by simp)]
        have := heights a (by simp); omega
      | cons b xs =>
        let ps := a::b::xs
        have ⟨same,count,time⟩ := pairs_spec ps
        have len : 2 ≤ ps.length := by simp [ps]
        have cap : ps.length ≤ 2^d*2 := by simpa [ps,pow_succ] using fit
        have np : (pairs ps).ret ≠ [] := List.ne_nil_of_length_pos (by omega)
        have small := ih (pairs ps).ret np (pairs_wf _ wf ord width) (same ▸ ord) (same ▸ width)
          (h+1) (pairs_height _ h heights) (by omega)
        obtain ⟨entries,well,height,cost⟩ := small
        rw [collapse]
        change _ = children ps ∧ _ ∧ _ ≤ h+(d+1) ∧
          (pairs ps).time+(collapse fallback (pairs ps).ret).time+1 ≤ 12*ps.length-1
        exact ⟨entries.trans same,well,show (collapse fallback (pairs ps).ret).ret.page.height ≤ h+(d+1) by omega,by omega⟩

def build (fallback : Child α) (xs : List (Child α)) : TimeM ℕ (Directory α) :=
  let p := collapse (tip fallback) (xs.map tip)
  ⟨p.ret,p.time+xs.length+1⟩

theorem build_correct (fallback : Child α) (xs : List (Child α)) (ne : xs ≠ [])
    (ordered : xs.Pairwise (fun a b => a.hi < b.lo)) (width : ∀ a ∈ xs, a.lo ≤ a.hi) :
    let p := build fallback xs
    p.ret.page.entries = xs ∧ p.ret.WellFormed ∧ p.ret.page.height ≤ Nat.clog 2 xs.length ∧
      p.time ≤ 13*xs.length+1 := by
  have hx : children (xs.map tip) = xs := by
    clear ne ordered width
    induction xs with
    | nil => rfl
    | cons a xs ih => simpa [children,page,Page.entries] using congrArg (a :: ·) ih
  have hw (p) (hp : p ∈ xs.map tip) : p.WellFormed := by
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp hp
    exact ⟨trivial,rfl,rfl⟩
  have hh (p) (hp : p ∈ xs.map tip) : p.page.height ≤ 0 := by
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp hp; rfl
  have ⟨he,hw',height,hc⟩ := collapse_spec (tip fallback) _ (by simpa using ne) hw (by rw [hx]; exact ordered)
    (by rw [hx]; exact width) 0 (Nat.clog 2 xs.length) hh (by simpa using Nat.le_pow_clog (by decide : 1<2) xs.length)
  simp only [List.length_map] at hc
  exact ⟨he.trans hx,hw',by simpa [build] using height,by dsimp [build]; omega⟩

end Directory
end DCH.IntervalTree.BTree
