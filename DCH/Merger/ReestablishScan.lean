module

public import DCH.Merger.ReestablishPacket
import Mathlib.Data.List.TakeWhile
import Mathlib.Tactic

/-! Scan the two threads at a packet incidence to prepare the temporary
split array. No absolute ranks are input or produced. The saved exterior
neighbors support interpolation at the first and last searched columns. -/

@[expose] public section
noncomputable section
namespace DCH.Merger.Reestablish
open Set Overlay
open scoped Classical

/-- The predecessor thread starts closest to the cursor and runs to the
left. The successor thread runs to the right. Either thread may be empty. -/
structure Cursor (L : List Point) (x : ℝ) where
  before : List Point
  after : List Point
  repr : L=before.reverse++after
  lower : ∀ p∈before, p.1≤x
  upper : ∀ p∈after, x<p.1

structure Run where
  copied : List Point
  next : Option Point
  work : ℕ

/-- One thread traversal stops after inspecting the first exterior row. -/
def scan (accept : Point → Bool) : List Point → Run
  | [] => ⟨[],none,1⟩
  | p::xs =>
    if accept p then
      let tail := scan accept xs
      ⟨p::tail.copied,tail.next,tail.work+3⟩
    else ⟨[],some p,2⟩

theorem scan_spec (accept : Point → Bool) (xs : List Point) :
    (scan accept xs).copied=xs.takeWhile accept ∧ (scan accept xs).next=(xs.dropWhile accept).head? ∧
    (scan accept xs).work≤3*(scan accept xs).copied.length+2 := by
  induction xs with
  | nil => simp [scan]
  | cons x xs ih =>
    cases h : accept x <;> simp [scan,h,ih.1,ih.2.1]
    have cost := ih.2.2
    rw [ih.1] at cost
    omega

structure Buffer where
  middle : List Point
  previous : Option Point
  following : Option Point
  work : ℕ

/-- Build a contiguous temporary sequence by reversing the copied
predecessor keys and appending the copied successors. -/
def Cursor.collect {L : List Point} {x : ℝ} (c : Cursor L x) (lo hi : ℝ) : Buffer :=
  let l := scan (fun p => decide (lo<p.1)) c.before
  let r := scan (fun p => decide (p.1≤hi)) c.after
  ⟨l.copied.reverse++r.copied,l.next,r.next,l.work+r.work+2*l.copied.length+3⟩

/-- A threshold rejected by the first remaining row is rejected by
every subsequent row in a monotone thread. -/
private theorem drop_all (f : Point→Bool) (xs : List Point) (R : Point→Point→Prop) (ordered : xs.Pairwise R)
    (down : ∀ a b, R a b → f a=false → f b=false) : ∀ p∈xs.dropWhile f, f p=false := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    cases h : f x
    · simp only [List.dropWhile_cons,h,Bool.false_eq_true,↓reduceIte,List.mem_cons]
      intro p hp
      exact hp.elim (fun e => e ▸ h) (fun m => down _ _ ((List.pairwise_cons.mp ordered).1 _ m) h)
    · simpa [h] using ih (List.pairwise_cons.mp ordered).2

/-- The two omitted threads are proof witnesses. Producing the buffer
reads only the copied rows and the two neighboring incidences. -/
theorem Cursor.collect_spec {L : List Point} {x : ℝ} (c : Cursor L x) {lo hi : ℝ} (mid : x∈Icc lo hi)
    (order : L.Pairwise fun a b => a.1<b.1) :
    let b := c.collect lo hi
    ∃ P Q : List Point, L=P++b.middle++Q ∧ b.previous=P.getLast? ∧ b.following=Q.head? ∧
      (∀ p∈P, p.1≤lo) ∧ (∀ p∈Q, hi<p.1) ∧ (∀ p∈b.middle, lo<p.1 ∧ p.1≤hi) ∧
      b.middle.length≤openColumns L lo hi+2 ∧ b.work≤5*b.middle.length+7 := by
  let takeL (p : Point) := decide (lo<p.1)
  let takeR (p : Point) := decide (p.1≤hi)
  let A := c.before.takeWhile takeL
  let B := c.after.takeWhile takeR
  let P := (c.before.dropWhile takeL).reverse
  let Q := c.after.dropWhile takeR
  have l := scan_spec takeL c.before
  have r := scan_spec takeR c.after
  have partsL : A++c.before.dropWhile takeL=c.before := List.takeWhile_append_dropWhile ..
  have partsR : B++Q=c.after := List.takeWhile_append_dropWhile ..
  have shape : L=P++(A.reverse++B)++Q := by
    rw [c.repr,←partsL,←partsR]
    simp only [List.reverse_append,List.append_assoc,P]
  have inside (p : Point) (mem : p∈A.reverse++B) : lo<p.1 ∧ p.1≤hi := by
    rcases List.mem_append.mp mem with m|m
    · have h := List.mem_reverse.mp m
      exact ⟨of_decide_eq_true (List.mem_takeWhile_imp (p:=takeL) h), (c.lower p ((List.takeWhile_sublist ..).subset h)).trans mid.2⟩
    · exact ⟨mid.1.trans_lt (c.upper p ((List.takeWhile_sublist ..).subset m)),of_decide_eq_true (List.mem_takeWhile_imp (p:=takeR) m)⟩
  have order' := order
  rw [c.repr] at order'
  obtain ⟨asc,desc,_⟩ := List.pairwise_append.mp order'
  have prev (p : Point) (m : p∈P) : p.1≤lo := by
    have no := drop_all takeL c.before (fun a b => b.1<a.1) (List.pairwise_reverse.mp asc) (by
      intro a b lt; simp [takeL]; exact fun ab => lt.le.trans ab) p (List.mem_reverse.mp m)
    simpa [takeL] using no
  have after (p : Point) (m : p∈Q) : hi<p.1 := by
    have no := drop_all takeR c.after (fun a b => a.1<b.1) desc (by
      intro a b lt; simp [takeR]; exact fun ab => ab.trans lt) p m
    simpa [takeR] using no
  have count := closed_open_columns L order lo hi
  have all : (A.reverse++B).countP (fun p => decide (p.1∈Icc lo hi))=(A.reverse++B).length :=
    List.countP_eq_length.mpr (fun p h => decide_eq_true ⟨(inside p h).1.le,(inside p h).2⟩)
  have closed : (A.reverse++B).length≤closedColumns L lo hi := by
    rw [closedColumns,shape,List.countP_append,List.countP_append,all]
    omega
  have rows : (c.collect lo hi).middle=A.reverse++B := by simp only [Cursor.collect,←l.1,←r.1,A,B,takeL,takeR]
  refine ⟨P,Q,rows ▸ shape,?_,?_,prev,after,rows ▸ inside,rows ▸ closed.trans count,?_⟩
  · simpa [Cursor.collect,P,takeL] using l.2.1
  · exact r.2.1
  · change (scan takeL c.before).work+(scan takeR c.after).work+2*(scan takeL c.before).copied.length+3 ≤ 5*((scan takeL c.before).copied.reverse++(scan takeR c.after).copied).length+7
    simp only [List.length_append,List.length_reverse]
    have low := l.2.2
    have high := r.2.2
    omega

end DCH.Merger.Reestablish
