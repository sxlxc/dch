module

public import DCH.IntervalTree.DirectoryMachine
public import DCH.Parametric.RecordQuery
import Mathlib.Tactic

/-! The read-only directory machine on a page of the ticket-bearing hierarchy.
The separator's homogeneous coordinates use only the two defining historical
keys, including at coincident endpoint projections and at permanent sentinels. -/

@[expose] public section
noncomputable section
namespace DCH.IntervalTree.Sentinels.Symbolic.RecordKeys.QueryPageMachine

open BTree BTree.Addressed.DirectoryMachine FingerTree.ReadCode.Block
open Cslib.Algorithms.Lean PointerMachine

/-- Encode an unbounded finite slope in the interval (-1,1). -/
def bounded (a : Ratio) : Ratio :=
  ⟨a.num, a.den + |a.num|, add_pos_of_pos_of_nonneg a.positive (abs_nonneg _)⟩

theorem bounded_value (a : Ratio) : (bounded a).value = finite a.value := by
  simp only [bounded, Ratio.value, finite, abs_div, abs_of_pos a.positive]
  field_simp [a.positive.ne']

def endpoint : Key → Ratio
  | .zero => .scalar 0
  | .bottom => .scalar (-1)
  | .top => .scalar 1
  | .crossing a b h => bounded (.contact a.point b.point h)

theorem endpoint_value (k : Key) : (endpoint k).value = k.logical.base := by
  cases k with
  | zero | bottom | top => simp [endpoint, Key.logical, Leaf.base, Ratio.scalar, Ratio.value]
  | crossing a b h => exact bounded_value (.contact a.point b.point h)

def midpoint (a b : Ratio) : Ratio :=
  ⟨a.num * b.den + b.num * a.den, 2 * a.den * b.den, by have := a.positive; have := b.positive; positivity⟩

theorem midpoint_value (a b : Ratio) : (midpoint a b).value = (a.value + b.value)/2 := by
  simp only [midpoint, Ratio.value]
  field_simp [a.positive.ne', b.positive.ne']

/-- Decoding may encounter a repeated sentinel. The decoded value at
either endpoint is zero under Lean's total division convention. -/
def decodedRatio (a : Ratio) : Ratio :=
  let d := a.den - |a.num|
  if h : 0 < d then ⟨a.num, d, h⟩
  else if h : d < 0 then ⟨-a.num, -d, neg_pos.mpr h⟩
  else .scalar 0

theorem decoded_value (a : Ratio) : (decodedRatio a).value = decode a.value := by
  have eq : decode a.value = a.num / (a.den - |a.num|) := by
    simp only [decode, Ratio.value, abs_div, abs_of_pos a.positive]
    rw [← div_self a.positive.ne', ← sub_div, div_div_div_cancel_right₀ a.positive.ne']
  rw [eq]
  unfold decodedRatio
  dsimp only
  split
  · rfl
  · split
    · exact neg_div_neg_eq ..
    · have zero : a.den - |a.num| = 0 := by linarith
      simp [Ratio.scalar, Ratio.value, zero]

def separator (a b : Key) := decodedRatio (midpoint (endpoint a) (endpoint b))

theorem separator_value (a b : Key) : (separator a b).value = a.logical.center b.logical := by
  simp [separator, decoded_value, midpoint_value, endpoint_value, Leaf.center]

/-- The nominal directory used for public queries after symbolic maintenance. -/
def directory {α : Type} : RecordKeys.Page α → BTree.Directory α
  | .tip a => .tip ⟨a.data, a.lo.logical.base, a.hi.logical.base⟩
  | .fork lo hi a b l r =>
    .fork lo.logical.base hi.logical.base ((a.logical.base+b.logical.base)/2) (directory l) (directory r)

def selected {α : Type} (x : WithTop ℝ) (p : RecordKeys.Page α) :=
  selectChild x (directory p)

/-- Resolve the secondary continuation and account separately for the
forty charged units per visited fork in the record-level query. -/
theorem query_selected {α β : Type} (x : WithTop ℝ) (child : α → TimeM ℕ β) (p : RecordKeys.Page α) :
    let z := p.query (fun k => decide (x < ↑k)) child
    z.ret = (child (selected x p).ret.data).ret ∧
      z.time + 40 = (child (selected x p).ret.data).time + 40 * (selected x p).time := by
  induction p with
  | tip a => simp [Page.query, selected, selectChild, BTree.Addressed.branch, directory]
  | fork lo hi a b l r il ir =>
    by_cases h : x < ↑(decode ((a.logical.base+b.logical.base)/2)) <;>
      simp only [Page.query,selected,selectChild,directory,BTree.Addressed.branch,Leaf.center,
        decide_eq_true_eq,h,↓reduceIte] at *
    · exact ⟨il.1,by omega⟩
    · exact ⟨ir.1,by omega⟩

def leaves {α : Type} : RecordKeys.Page α → ℕ
  | .tip _ => 1
  | .fork _ _ _ _ l r => leaves l + leaves r

def fresh (h : Heap 4) := h.keys.sup Nat.succ

private theorem fresh_free (h : Heap 4) : fresh h ∉ h.keys :=
  fun mem => Nat.not_succ_le_self _ (Finset.le_sup (f:=Nat.succ) mem)

theorem insert_fresh (h : Heap 4) (r : Fin 4 → Word) :
    (∀ i v, h.lookup i = some v → (h.insert (fresh h) r).lookup i = some v) ∧
    (h.insert (fresh h) r).keys.card = h.keys.card + 1 := by
  constructor
  · intro i v hi
    have ne : i ≠ fresh h := fun eq => fresh_free h (eq ▸ Finmap.mem_of_lookup_eq_some hi)
    rw [Finmap.lookup_insert_of_ne _ ne]
    exact hi
  · have eq : (h.insert (fresh h) r).keys = insert (fresh h) h.keys := by
      ext i
      simp [Finmap.mem_keys]
    rw [eq, Finset.card_insert_of_notMem (fresh_free _)]

/-- A concrete heap image. Each fork caches its homogeneous separator
once. Existing caller rows are preserved. -/
def materialize {α : Type} (handle : α → ℕ) (h : Heap 4) :
    RecordKeys.Page α → Heap 4 × ℕ
  | .tip a => (h.insert (fresh h) (row .nil .nil (.ptr (handle a.data)) .nil), fresh h)
  | .fork _ _ a b l r =>
    let (h₁, i) := materialize handle h l
    let (h₂, j) := materialize handle h₁ r
    let cut := separator a b
    (h₂.insert (fresh h₂) (row (.scalar cut.num) (.scalar cut.den) (.ptr i) (.ptr j)), fresh h₂)

theorem materialize_spec {α : Type} (handle : α → ℕ) (h : Heap 4) (p : RecordKeys.Page α) :
    let (out,root) := materialize handle h p
    Stored (fun c => handle c.data) out (directory p) root ∧
      (∀ i v, h.lookup i = some v → out.lookup i = some v) ∧
      out.keys.card + 1 = h.keys.card + 2 * leaves p := by
  induction p generalizing h with
  | tip a =>
    obtain ⟨kept, size⟩ := insert_fresh h (row .nil .nil (.ptr (handle a.data)) .nil)
    exact ⟨.tip (Finmap.lookup_insert _), kept, by dsimp [materialize,leaves]; omega⟩
  | fork lo hi a b l r il ir =>
    let left := materialize handle h l
    let right := materialize handle left.1 r
    obtain ⟨sl, kl, cl⟩ := il h
    obtain ⟨sr, kr, cr⟩ := ir left.1
    let cut := separator a b
    let words := row (.scalar cut.num) (.scalar cut.den) (.ptr left.2) (.ptr right.2)
    obtain ⟨kept, size⟩ := insert_fresh right.1 words
    refine ⟨.fork cut (separator_value a b) (Finmap.lookup_insert _) ((sl.mono kr).mono kept)
      (sr.mono kept), fun i v hv => kept _ _ (kr _ _ (kl i v hv)), ?_⟩
    change (right.1.insert (fresh right.1) words).keys.card + 1 = h.keys.card + 2*(leaves l+leaves r)
    change left.1.keys.card + 1 = _ at cl
    change right.1.keys.card + 1 = _ at cr
    omega

/-- Execution on the actual ticket-page heap image. The time charged here
covers branch selection through the point at which the secondary is called. -/
theorem query_call {α : Type} (handle : α → ℕ) (h : Heap 4) (p : RecordKeys.Page α)
    (x : Option Ratio) (reg : Registers 6) (ptr : reg 0 = .ptr (materialize handle h p).2)
    (args : Probe x reg) :
    let heap := (materialize handle h p).1
    ∃ fin, ∃ call : program.machine.Call (state 0 reg heap) (state 10 fin heap),
      fin 0 = .ptr (handle (selected (probeValue x) p).ret.data) ∧
      call.time ≤ 8 * ((directory p).page.height + 1) ∧ ∀ s ∈ call.states, s.heap = heap := by
  obtain ⟨fin,call,out,_,time,stable⟩ := lookup_call (materialize_spec handle h p).1 x reg ptr args
  exact ⟨fin,call,out,time.trans (Nat.mul_le_mul_left 8 (select_height ..)),stable⟩

end DCH.IntervalTree.Sentinels.Symbolic.RecordKeys.QueryPageMachine
