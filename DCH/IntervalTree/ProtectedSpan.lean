module

public import DCH.IntervalTree.Stage
import Mathlib.Tactic

/-! A visible line promises its full envelope activity. A hidden
line promises the span of its retained bucket. This distinction lets
an endpoint split narrow an exposed line's bucket during a promotion:
the witnesses subsequently require exactly the old activity interval. -/

@[expose] public section
noncomputable section
namespace DCH.IntervalTree.Maintenance
open Parametric Cslib.Algorithms.Lean Set Sentinels BTree
open scoped Classical
variable {H : Type} {D : ℕ→ℕ}

def pledge (s : Mutable H) (A : ℕ→Set ℝ) (i : ℕ) :=
  if s.db.links.canonical.owner i=none then s.span i else finite ⁻¹' A i

theorem cover_span {g A} (hp : VerticalHeap H D) (point : ℕ→Point) (s : Mutable H) (v : Sound hp point g A s) (i : ℕ) :
    finite ⁻¹' A i ⊆ s.span i := by
  intro x hx
  have ⟨_,_,z,mem,here,fit⟩ := v.cover i ⟨_,hx⟩
  simpa [Mutable.span,here,v.fields z mem] using fit hx

theorem pledge_span {g A} (hp : VerticalHeap H D) (point : ℕ→Point) (s : Mutable H) (v : Sound hp point g A s) (i : ℕ) :
    pledge s A i ⊆ s.span i := by
  by_cases hidden : s.db.links.canonical.owner i=none
  · simp [pledge,hidden]
  · simpa [pledge,hidden] using cover_span hp point s v i

def Kept (s t : Mutable H) (A B : ℕ→Set ℝ) (i : ℕ) :=
  t.db.links.actual.owner i≠none → s.db.links.actual.owner i≠none ∧ pledge s A i ⊆ pledge t B i

theorem Kept.trans {s t v : Mutable H} {A B C i} (one : Kept s t A B i) (two : Kept t v B C i) : Kept s v A C i :=
  fun held => let y := two held; let x := one y.1; ⟨x.1,x.2.trans y.2⟩

theorem key_pledge {g A} (hg : 2≤g) (hp : VerticalHeap H D) (point : ℕ→Point) (s : Mutable H)
    (v : Sound hp point g A s) (pool : Finset ℕ) (scope : s.Within pool) (x : ℝ) (i : ℕ) :
    Kept s (insertKey hp g point s x).ret A A i := by
  let out := (insertKey hp g point s x).ret
  change Kept s out A A i
  have same := (insertKey_sound hg hp point s v pool scope x).2.2.2.1 i
  change out.db.links.canonical.owner i=none ↔ _ at same
  by_cases hidden : s.db.links.canonical.owner i=none
  · have ih := hidden_insert hg hp point s v i hidden x
    intro held; exact ⟨(ih held).1,by simpa only [pledge,hidden,same.mpr hidden,ite_true] using (ih held).2⟩
  · have existsA : out.db.links.actual.owner i≠none → s.db.links.actual.owner i≠none := by
      have fields := Addressed.putExtent_ok hg x s.endpoints v.tree s.extents v.fields
      have rule := (BucketMemory.splits_ok hp point s.bounds s.db v.store (Addressed.add g x s.endpoints).ret.2).2.2 i
      change _=if _ then _ else _ at rule
      intro retained no; apply retained
      simpa [out,insertKey,fields.1,no,BucketMemory.touched] using rule
    have visible : out.db.links.canonical.owner i≠none := fun h => hidden (same.mp h)
    exact fun held => ⟨existsA held,by simp [pledge,hidden,visible]⟩

theorem keys_pledge {g A} (hg : 2≤g) (hp : VerticalHeap H D) (point : ℕ→Point) (s : Mutable H)
    (v : Sound hp point g A s) (pool : Finset ℕ) (scope : s.Within pool) (xs : List ℝ) (i : ℕ) :
    Kept s (keys hp g point s xs).ret A A i := by
  induction xs generalizing s with
  | nil => exact fun held => ⟨held,Subset.rfl⟩
  | cons x xs ih =>
    have ⟨ok,sc,_,_,_⟩ := insertKey_sound hg hp point s v pool scope x
    exact (key_pledge hg hp point s v pool scope x i).trans (ih _ ok sc)

theorem write_pledge {g A} (hp : VerticalHeap H D) (point : ℕ→Point) (s : Mutable H) (v : Sound hp point g A s)
    (i : ℕ) (fresh : ∀ j, s.db.links.actual.owner j≠none → point j=point i → j=i) (d : Option Target)
    (k : ℕ) (safe : k≠i ∨ d=none) :
    Kept s (write hp point s i d).ret A (Function.update A i (activityOf d)) k := by
  let dst := d.map Target.placement
  let mid := (BucketMemory.revise hp point s.extents s.db i dst).ret
  let out := (write hp point s i d).ret
  change Kept s out A (Function.update A i (activityOf d)) k
  have ⟨_,_,home,_,rule⟩ := BucketMemory.changeLine_ok hp point s.extents s.db v.store v.distinct i fresh dst v.dense
  have ⟨_,_,canon,actual⟩ := BucketMemory.revise_ok hp point s.extents s.db v.store v.distinct i fresh dst
  change out.db.links.canonical.owner=Function.update _ _ _ at home
  change mid.links.canonical.owner=Function.update _ _ _ at canon
  change mid.links.actual.owner=Function.update _ _ _ at actual
  have after_ := rule k
  change out.db.links.actual.owner k=if ∃ u, s.db.links.actual.owner i=some u ∧ mid.links.dirty u ∧ mid.links.actual.owner k=some u then mid.links.canonical.owner k else mid.links.actual.owner k at after_
  by_cases eq : k=i
  · subst k; obtain rfl := safe.resolve_left (by simp)
    have same : mid.links.actual.owner i=s.db.links.actual.owner i := by rw [actual,Function.update_self]; rfl
    have absent : mid.links.canonical.owner i=none := by rw [canon,Function.update_self]; rfl
    have off : out.db.links.canonical.owner i=none := by rw [home,Function.update_self]; rfl
    intro held
    have still : out.db.links.actual.owner i=s.db.links.actual.owner i := by
      split_ifs at after_
      · exact (held (after_.trans absent)).elim
      · exact after_.trans same
    refine ⟨fun no => held (still.trans no),?_⟩
    have wide : out.span i=s.span i := by simp [Mutable.span,still]; rfl
    simpa only [pledge,off,ite_true,wide] using pledge_span hp point s v i
  · have before : mid.links.actual.owner k=s.db.links.actual.owner k := (congrFun actual k).trans (Function.update_of_ne eq ..)
    have stable : out.db.links.canonical.owner k=s.db.links.canonical.owner k := (congrFun home k).trans (Function.update_of_ne eq ..)
    have old : out.db.links.actual.owner k≠none → s.db.links.actual.owner k≠none := by
      intro held no; apply held
      rw [after_]; simp [before,no]
    by_cases hidden : s.db.links.canonical.owner k=none
    · have a := hidden_write hp point s v i k fresh d eq hidden
      exact fun held => ⟨old held,by simpa [pledge,stable,hidden] using (a held).2⟩
    · exact fun held => ⟨old held,by simp [pledge,stable,hidden,eq]⟩

theorem writes_pledge {g A} (hp : VerticalHeap H D) (point : ℕ→Point) (s : Mutable H) (v : Sound hp point g A s)
    (pool : Finset ℕ) (inside : s.Within pool) (inj : Set.InjOn point pool) (xs : List Edit)
    (registered : ∀ e ∈ xs, e.1 ∈ pool) (geo : ∀ e ∈ xs, ∀ t, e.2=some t → t.Good s)
    (i : ℕ) (safe : ∀ e ∈ xs, i≠e.1 ∨ e.2=none) : Kept s (writeAll hp point s xs).ret A (afterActivity A xs) i := by
  induction xs generalizing s A with
  | nil => exact fun held => ⟨held,Subset.rfl⟩
  | cons e es ih =>
    obtain ⟨k,d⟩ := e
    have present := registered (k,d) List.mem_cons_self
    have fresh (j) (held : s.db.links.actual.owner j≠none) (eq : point j=point k) : j=k := by
      obtain ⟨u,atU⟩ := Option.ne_none_iff_exists'.mp held; exact inj (inside j u atU) present eq
    let out := (write hp point s k d).ret
    have ok := write_sound hp point s v k fresh d (geo _ List.mem_cons_self)
    have mask := write_within hp point s v pool inside k present inj d
    exact (write_pledge hp point s v k fresh d i (safe _ List.mem_cons_self)).trans (ih out ok mask
      (fun x m => registered x (List.mem_cons_of_mem _ m)) (fun x m => geo x (List.mem_cons_of_mem _ m)) (fun x m => safe x (List.mem_cons_of_mem _ m)))

end DCH.IntervalTree.Maintenance
