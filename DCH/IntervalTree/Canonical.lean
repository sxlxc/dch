module

public import DCH.IntervalTree.Placement
public import Mathlib.Data.EReal.Basic
public import Cslib.Algorithms.Lean.TimeM
import Mathlib.Tactic

/-! Canonical placement of a chunk in the interval tree. Branches are
comparisons inside a multiway node, slots are the physical secondary
structures. A boundary exactly at a separator is handled in the ancestor. -/

@[expose] public section
noncomputable section
namespace DCH.IntervalTree
open Set Envelope Cslib.Algorithms.Lean

structure Range where
  lo : EReal
  hi : EReal
  sorted : lo ≤ hi

def Range.points (r : Range) := {x : ℝ | r.lo ≤ x ∧ (x : EReal) ≤ r.hi}

inductive Layout (ν : Type*)
  | stop
  | slot (id : ν) (next : Layout ν)
  | cut (c : ℝ) (left right : Layout ν)

namespace Layout
variable {ν : Type*}

def materialize (bucket : ν → Finset Point) : Layout ν → Index
  | .stop => .stop
  | .slot u t => .bucket (bucket u) (t.materialize bucket)
  | .cut c l r => .cut c (l.materialize bucket) (r.materialize bucket)

/-- Locate the deepest slot reached by both endpoints. A run of cuts can
represent a binary search among many children, with a single common parent. -/
def canonical (I : Range) : Layout ν → TimeM ℕ (Option ν)
  | .stop => ⟨none,1⟩
  | .slot u t => do
    let child ← t.canonical I
    TimeM.tick 1
    return child.or (some u)
  | .cut c l r => do
    TimeM.tick 1
    if I.hi < c then l.canonical I else do
      TimeM.tick 1
      if (c : EReal) < I.lo then r.canonical I else pure none

def depth : Layout ν → ℕ
  | .stop => 0
  | .slot _ t => 1+t.depth
  | .cut _ l r => 1+max l.depth r.depth

theorem canonical_cost (t : Layout ν) (I : Range) :
    (t.canonical I).time ≤ 2*t.depth+1 := by
  induction t with
  | stop => simp [canonical,depth]
  | slot u t ih => simp [canonical,depth]; omega
  | cut c l r il ir =>
    simp only [canonical,TimeM.time_bind,TimeM.time_tick,depth]
    split
    · omega
    · simp only [TimeM.time_bind,TimeM.time_tick]
      split
      · omega
      · simp; omega

/-- Physical spans for all storage nodes, in tree order. -/
def slots (D : Set ℝ) : Layout ν → List (ν × Set ℝ)
  | .stop => []
  | .slot u t => (u,D) :: t.slots D
  | .cut c l r => l.slots (D ∩ Iio c) ++ r.slots (D ∩ Ioi c)

/-- The canonical node physically contains the whole chunk, including
its finite endpoints. Unbounded chunks require no special real sentinels. -/
theorem canonical_span (I : Range) (t : Layout ν) {u : ν} {D : Set ℝ}
    (within : I.points ⊆ D) (hc : (t.canonical I).ret = some u) :
    ∃ D' : Set ℝ, (u,D') ∈ t.slots D ∧ I.points ⊆ D' := by
  induction t generalizing D with
  | stop => simp [canonical] at hc
  | slot v t ih =>
    cases he : (t.canonical I).ret with
    | none =>
      have hv : v = u := by simpa [canonical,he] using hc
      exact ⟨D,by simp [slots,hv],within⟩
    | some w =>
      have hw : w = u := by simpa [canonical,he] using hc
      obtain ⟨D',hm,hs⟩ := ih within (hw ▸ he)
      exact ⟨D',List.mem_cons_of_mem _ hm,hs⟩
  | cut c l r il ir =>
    by_cases hl : I.hi < c
    · have sub : I.points ⊆ D ∩ Iio c := fun x hx =>
        ⟨within hx,EReal.coe_lt_coe_iff.mp (hx.2.trans_lt hl)⟩
      obtain ⟨D',hD,hI⟩ := il sub (by simpa [canonical,hl] using hc)
      exact ⟨D',List.mem_append_left _ hD,hI⟩
    · by_cases hr : (c : EReal) < I.lo
      · have sub : I.points ⊆ D ∩ Ioi c := fun x hx =>
          ⟨within hx,EReal.coe_lt_coe_iff.mp (hr.trans_le hx.1)⟩
        obtain ⟨D',hD,hI⟩ := ir sub (by simpa [canonical,hl,hr] using hc)
        exact ⟨D',List.mem_append_right _ hD,hI⟩
      · simp [canonical,hl,hr] at hc

theorem rooted_canonical (I : Range) (root : ν) (t : Layout ν) :
    ∃ u, ((Layout.slot root t).canonical I).ret = some u := by
  cases he : (t.canonical I).ret <;> simp [canonical,he]

private theorem slots_within (t : Layout ν) {D D' : Set ℝ} {u : ν}
    (h : (u,D') ∈ t.slots D) : D' ⊆ D := by
  induction t generalizing D with
  | stop => simp [slots] at h
  | slot v t ih =>
    rcases List.mem_cons.mp h with hh | ht
    · rw [show D' = D from congrArg Prod.snd hh]
    · exact ih ht
  | cut c l r il ir =>
    rcases List.mem_append.mp h with hl | hr
    · exact (il hl).trans inter_subset_left
    · exact (ir hr).trans inter_subset_left

theorem placed_of_slot (t : Layout ν) (buckets : ν → Finset Point) {D D' I : Set ℝ} {u : ν} {a : Point}
    (h : (u,D') ∈ t.slots D) (hb : a ∈ buckets u) (hf : I ⊆ D') :
    (t.materialize buckets).Placed a I := by
  induction t generalizing D with
  | stop => simp [slots] at h
  | slot v t ih =>
    rcases List.mem_cons.mp h with hh | ht
    · have he : u = v := congrArg Prod.fst hh
      exact Or.inl (he ▸ hb)
    · exact Or.inr (ih ht)
  | cut c l r il ir =>
    rcases List.mem_append.mp h with hl | hr
    · exact Or.inl ⟨hf.trans ((slots_within l hl).trans inter_subset_right),il hl⟩
    · exact Or.inr ⟨hf.trans ((slots_within r hr).trans inter_subset_right),ir hr⟩

/-- Owner updates establish the very placement hypothesis used by the
vertical-minimum and arbitrary-line queries on the materialized tree. -/
theorem covers_owners [DecidableEq ν] (t : Layout ν) (owner : Owners ν)
    (live : Finset Point) (groups : Finset (Finset Point)) (span : ν → Set ℝ)
    (block : Point → Finset Point) (hn : live.Nonempty) (parts : live = groups.biUnion id)
    (uniqueBlock : ∀ B ∈ groups, ∀ a ∈ B, block a = B)
    (addr : ∀ u, (∃ a ∈ live, owner a = some u) → (u,span u) ∈ t.slots univ)
    (ho : SpansActive live span (fun a => activity (block a) a) owner) :
    (t.materialize (occupants live owner)).Covers live ∅ univ := by
  apply covers_blocks hn parts
  intro B hB hne x
  obtain ⟨a,ha,he⟩ := envelope_attained B hne x
  have act := (active_iff_eq ha x).mpr he
  have mem : a ∈ live := parts ▸ Finset.mem_biUnion.mpr ⟨B,hB,ha⟩
  have eqB := uniqueBlock B hB a ha
  obtain ⟨u,hu,hs⟩ := ho a mem (by simpa [eqB] using (show (activity B a).Nonempty from ⟨x,act⟩))
  refine ⟨a,ha,act,activity B a,act,t.placed_of_slot _ (addr u ⟨a,mem,hu⟩) ?_ (by simpa [eqB] using hs)⟩
  exact Finset.mem_filter.mpr ⟨mem,hu⟩

end Layout
end DCH.IntervalTree
