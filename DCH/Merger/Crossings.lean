module

public import DCH.Merger.Interface
import Mathlib.Tactic

/-! # Linear overlay of two input chains

One comparison discards the edge whose right endpoint comes first. A cell
records either an isolated equality or a whole interval of equal heights.
Endpoint equalities are included even when the two chains only touch.
-/

@[expose] public section
noncomputable section
namespace DCH.Merger.Overlay
open Set

structure Edge where
  l : Point
  r : Point

def Edge.On (e : Edge) (q : Point) : Prop :=
  q.1 ∈ Icc e.l.1 e.r.1 ∧ q.2 = edgeHeight e.l e.r q.1

def Edge.Valid (e : Edge) : Prop := e.l.1 < e.r.1 ∨ e.l = e.r

def Edge.Before (e f : Edge) : Prop := e.r.1 < f.l.1 ∨ e.r = f.l

theorem Edge.on_right {e : Edge} (h : e.Valid) : e.On e.r := by
  rcases h with h | h
  · refine ⟨⟨h.le,le_rfl⟩,?_⟩
    dsimp [edgeHeight,edgeSlope]
    field_simp
    ring
  · simp [On,h,edgeHeight]

theorem Edge.at_left {e : Edge} {q : Point} (h : e.On q) (hx : q.1 = e.l.1) : q = e.l :=
  Prod.ext hx (by simpa [edgeHeight,hx] using h.2)

def edges : List Point → List Edge
  | [] => []
  | [a] => [⟨a,a⟩]
  | a::b::tail => ⟨a,b⟩ :: edges (b::tail)

@[simp] theorem edges_length (L : List Point) : (edges L).length = L.length := by
  induction L using edges.induct <;> simp_all [edges]

private theorem left_mem {L : List Point} {e : Edge} (he : e ∈ edges L) : e.l ∈ L := by
  induction L using edges.induct with
  | case1 => simp [edges] at he
  | case2 a =>
    simp [edges] at he
    simp [he]
  | case3 a b L ih =>
    rcases List.mem_cons.mp he with rfl | ht
    · simp
    · exact List.mem_cons_of_mem _ (ih ht)

theorem edges_ordered {L : List Point} (hs : L.Pairwise (fun a b => a.1 < b.1)) :
    (∀ e ∈ edges L, e.Valid) ∧ (edges L).Pairwise Edge.Before := by
  induction L using edges.induct with
  | case1 => simp [edges]
  | case2 a => simp [edges,Edge.Valid]
  | case3 a b L ih =>
    obtain ⟨ha,hb⟩ := List.pairwise_cons.mp hs
    obtain ⟨hv,ht⟩ := ih hb
    refine ⟨?_, List.pairwise_cons.mpr ⟨?_,ht⟩⟩
    · intro e he
      rcases List.mem_cons.mp he with rfl|he
      · exact .inl (ha b (by simp))
      · exact hv _ he
    · intro e he
      rcases List.mem_cons.mp (left_mem he) with h|ht
      · exact .inr h.symm
      · exact .inl ((List.pairwise_cons.mp hb).1 _ ht)

/-- The affine line supporting the closed edge. -/
def Edge.intercept (e : Edge) : ℝ := e.l.2 - edgeSlope e.l e.r * e.l.1

private theorem affine_eq (e : Edge) (x : ℝ) :
    edgeHeight e.l e.r x = edgeSlope e.l e.r*x+e.intercept := by
  unfold edgeHeight Edge.intercept
  ring

/-- Projected equality interval, with the originating edge to recover the
ordinate. A singleton interval represents an isolated contact. -/
structure Contact where
  edge : Edge
  lo : ℝ
  hi : ℝ

def Contact.On (c : Contact) (p : Point) : Prop :=
  p.1 ∈ Icc c.lo c.hi ∧ p.2 = edgeHeight c.edge.l c.edge.r p.1

def intersect (a b : Edge) : Option Contact :=
  let lo := max a.l.1 b.l.1
  let hi := min a.r.1 b.r.1
  if hi < lo then none else
    if edgeSlope a.l a.r = edgeSlope b.l b.r then
      if a.intercept = b.intercept then some ⟨a,lo,hi⟩ else none
    else
      let x := (b.intercept-a.intercept)/(edgeSlope a.l a.r-edgeSlope b.l b.r)
      if lo ≤ x ∧ x ≤ hi then some ⟨a,x,x⟩ else none

theorem intersect_spec (a b : Edge) (p : Point) :
    (∃ c, intersect a b = some c ∧ c.On p) ↔ a.On p ∧ b.On p := by
  let lo := max a.l.1 b.l.1
  let hi := min a.r.1 b.r.1
  let m := edgeSlope a.l a.r
  let n := edgeSlope b.l b.r
  have goal_eq : a.On p ∧ b.On p ↔
      (lo ≤ p.1 ∧ p.1 ≤ hi) ∧ p.2 = edgeHeight a.l a.r p.1 ∧
      m*p.1+a.intercept = n*p.1+b.intercept := by
    simp only [Edge.On,mem_Icc,lo,hi,max_le_iff,le_min_iff,affine_eq,m,n]
    grind
  rw [goal_eq]
  let x := (b.intercept-a.intercept)/(m-n)
  have formula : intersect a b = (if hi < lo then none else
      if m = n then (if a.intercept = b.intercept then some ⟨a,lo,hi⟩ else none)
      else if lo ≤ x ∧ x ≤ hi then some ⟨a,x,x⟩ else none) := rfl
  rw [formula]
  by_cases gap : hi < lo
  · simp [gap]
    grind
  by_cases parallel : m = n
  · by_cases same : a.intercept = b.intercept
    · simp [gap,parallel,same,Contact.On,Icc]
    · simp [gap,parallel,same]
  have solve : m*p.1+a.intercept = n*p.1+b.intercept ↔ p.1 = x := by
    rw [show x = (b.intercept-a.intercept)/(m-n) from rfl,eq_div_iff (sub_ne_zero.mpr parallel)]
    constructor <;> intro he <;> linarith
  rw [solve]
  by_cases inside : lo ≤ x ∧ x ≤ hi
  · simp [gap,parallel,inside,Contact.On]
    grind
  · simp [gap,parallel,inside]
    grind

def sweep : List Edge → List Edge → List (Edge × Edge)
  | [], _ => []
  | _::_, [] => []
  | a::A, b::B => (a,b) :: (if a.r.1 ≤ b.r.1 then sweep A (b::B) else sweep (a::A) B)
termination_by A B => A.length + B.length
decreasing_by all_goals simp

def Graph (A : List Edge) (p : Point) : Prop := ∃ a ∈ A, a.On p

@[simp] private theorem graph_cons (a : Edge) (A : List Edge) (p : Point) :
    Graph (a::A) p ↔ a.On p ∨ Graph A p := by simp [Graph]

/-- An edge discarded by the sweep can meet a later partner edge only at
the current partner's right endpoint. The current comparison includes it. -/
private theorem reaches_current {a b : Edge} {B : List Edge} {p : Point}
    (ordered : (b::B).Pairwise Edge.Before) (hb : b.Valid)
    (hstop : a.r.1 ≤ b.r.1) (ha : a.On p) (h : Graph (b::B) p) : b.On p := by
  rcases (graph_cons ..).mp h with h | ⟨f,hf,hp⟩
  · exact h
  · rcases (List.pairwise_cons.mp ordered).1 f hf with he | he
    · exact ((hp.1.1.trans (ha.1.2.trans hstop)).not_gt he).elim
    · have hx : p.1 = f.l.1 := le_antisymm ((ha.1.2.trans hstop).trans_eq (congrArg Prod.fst he)) hp.1.1
      rw [Edge.at_left hp hx,←he]
      exact Edge.on_right hb

private theorem exists_head {α : Type} (a : α) (A : List α) (P : α → Prop) :
    (∃ e ∈ a::A, P e) ↔ P a ∨ ∃ e ∈ A, P e := by simp

theorem sweep_spec (A B : List Edge) (oa : A.Pairwise Edge.Before) (ob : B.Pairwise Edge.Before)
    (va : ∀ a ∈ A, a.Valid) (vb : ∀ b ∈ B, b.Valid) (p : Point) :
    (∃ e ∈ sweep A B, e.1.On p ∧ e.2.On p) ↔ Graph A p ∧ Graph B p := by
  cases A with
  | nil => simp [sweep,Graph]
  | cons a A =>
    cases B with
    | nil => simp [sweep,Graph]
    | cons b B =>
      by_cases he : a.r.1 ≤ b.r.1
      · have ih := sweep_spec A (b::B) (List.pairwise_cons.mp oa).2 ob
          (fun e hm => va e (List.mem_cons_of_mem _ hm)) vb p
        simp only [sweep,he,↓reduceIte,exists_head,ih,graph_cons]
        have take (h : a.On p) (k : Graph B p) := reaches_current ob (vb b (by simp)) he h
          ((graph_cons ..).mpr (.inr k))
        tauto
      · have ih := sweep_spec (a::A) B oa (List.pairwise_cons.mp ob).2 va
          (fun e hm => vb e (List.mem_cons_of_mem _ hm)) p
        simp only [sweep,he,↓reduceIte,exists_head,ih,graph_cons]
        have take (h : b.On p) (k : Graph A p) := reaches_current oa (va a (by simp)) (le_of_not_ge he) h
          ((graph_cons ..).mpr (.inr k))
        tauto
termination_by A.length+B.length
decreasing_by all_goals subst_vars; simp

theorem sweep_linear (A B : List Edge) : (sweep A B).length ≤ A.length+B.length := by
  cases A with
  | nil => simp [sweep]
  | cons a A =>
    cases B with
    | nil => simp [sweep]
    | cons b B =>
      by_cases he : a.r.1 ≤ b.r.1
      · have ih := sweep_linear A (b::B)
        simp [sweep,he] at *
        omega
      · have ih := sweep_linear (a::A) B
        simp [sweep,he] at *
        omega
termination_by A.length+B.length
decreasing_by all_goals simp

def contacts (A B : List Point) : List Contact × ℕ :=
  let visited := sweep (edges A) (edges B)
  (visited.filterMap fun e => intersect e.1 e.2,visited.length)

/-- Equality of the two entire finite polygonal graphs, including isolated
vertices, crossings at vertices and stretches of coinciding edges. -/
theorem contacts_correct {A B : List Point} (ha : A.Pairwise (fun p q => p.1 < q.1))
    (hb : B.Pairwise (fun p q => p.1 < q.1)) (p : Point) :
    (∃ c ∈ (contacts A B).1, c.On p) ↔ Graph (edges A) p ∧ Graph (edges B) p := by
  obtain ⟨va,oa⟩ := edges_ordered ha
  obtain ⟨vb,ob⟩ := edges_ordered hb
  rw [← sweep_spec _ _ oa ob va vb]
  simp only [contacts,List.mem_filterMap]
  constructor
  · rintro ⟨c,⟨e,he,hi⟩,hc⟩
    exact ⟨e,he,(intersect_spec ..).mp ⟨c,hi,hc⟩⟩
  · rintro ⟨e,he,h⟩
    obtain ⟨c,hi,hc⟩ := (intersect_spec ..).mpr h
    exact ⟨c,⟨e,he,hi⟩,hc⟩

theorem contacts_linear (A B : List Point) :
    (contacts A B).1.length ≤ (contacts A B).2 ∧ (contacts A B).2 ≤ A.length+B.length := by
  exact ⟨List.length_filterMap_le ..,by simpa [contacts] using sweep_linear (edges A) (edges B)⟩

end DCH.Merger.Overlay
