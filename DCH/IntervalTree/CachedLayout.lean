module

public import DCH.IntervalTree.ResidentDirectional
import Mathlib.Tactic

/-! The query layout and canonical placement of the actual endpoint
directories. Each routing fork shares the cut stored by endpoint insertion. -/

@[expose] public section
noncomputable section
namespace DCH.IntervalTree.BTree.Cached
open Set

def route : (h : ℕ) → Tree h → Route NodeName
  | 0,x => .child (0,x) .stop
  | h+1,t => .child (h+1,t.dir.low) (t.dir.page.route (fun c => route h c.data)).layout

def Root.layout : Root → Layout NodeName
  | .empty => .slot (0,0) .stop
  | .live h t => (route h t).layout

theorem ordered_route {g h min} (t : Tree h) (vt : Valid g min h t)
    (bucket : NodeName → Finset Point) (S : Finset Point) (contents : ∀ u, bucket u ⊆ S)
    (D : Set ℝ) (conn : D.OrdConnected) (within : ∀ x ∈ keys h t, x ∈ D) :
    ((route h t).layout.materialize bucket).Ordered S D := by
  induction h generalizing min D with
  | zero => exact ⟨contents _,trivial⟩
  | succ h ih =>
    obtain ⟨page,children⟩ := vt
    refine ⟨contents _,?_⟩
    apply Page.route_ordered _ Child.lo Child.hi _ S bucket (Directory.fields page.fields).1 D conn page.widths
    · intro c hc
      have ext := good_extrema (children c hc)
      exact ⟨within _ (List.mem_flatMap.mpr ⟨c,hc,ext.first⟩),within _ (List.mem_flatMap.mpr ⟨c,hc,ext.last⟩)⟩
    · intro c hc E econn lower upper
      apply ih c.data (children c hc).2 E econn
      intro y hy
      exact econn.out lower upper ((good_extrema (children c hc)).bound y hy)

theorem Root.ordered_layout {g} (t : Root) (valid : t.Valid g) (bucket : NodeName → Finset Point)
    (S : Finset Point) (contents : ∀ u, bucket u ⊆ S) : (t.layout.materialize bucket).Ordered S univ := by
  cases t with
  | empty => exact ⟨contents _,trivial⟩
  | live h t => exact ordered_route t valid bucket S contents univ ordConnected_univ (by simp)

theorem route_budget {g h min} (t : Tree h) (vt : Valid g min h t) (bucket : NodeName → Finset Point) (K : ℕ) :
    ((route h t).layout.materialize bucket).queryBudget K ≤ (h+1)*levelCost g K+1 := by
  induction h generalizing min with
  | zero => change K+1+1 ≤ 1*levelCost g K+1; unfold levelCost; omega
  | succ h ih =>
    obtain ⟨page,children⟩ := vt
    have b := Page.route_budget t.dir.page (fun c => route h c.data) bucket K _
      (fun c hc => ih c.data (children c hc).2)
    change K+1+_ ≤ ((h+1)+1)*levelCost g K+1
    rw [Nat.add_mul,Nat.one_mul]
    have height := page.shape
    unfold levelCost at *; omega

theorem Root.query_budget {g} (t : Root) (hg : 2 ≤ g) (valid : t.Valid g) (bucket : NodeName → Finset Point)
    (K : ℕ) :
    (t.layout.materialize bucket).queryBudget K ≤ (Nat.log g t.keys.length+2)*levelCost g K+1 := by
  have h := (t.bounds hg valid).1
  have reach := Nat.mul_le_mul_right (levelCost g K) (show t.height+1 ≤ Nat.log g t.keys.length+2 by omega)
  apply le_trans _ (Nat.add_le_add_right reach 1)
  cases t with
  | empty => change K+1+1 ≤ (0+1)*levelCost g K+1; unfold levelCost; omega
  | live h t => exact route_budget t valid bucket K

theorem Root.home (t : Root) (I : Range) : ∃ u, (t.layout.canonical I).ret = some u := by
  cases t with
  | empty => exact Layout.rooted_canonical ..
  | live h t => cases h <;> exact Layout.rooted_canonical ..

/-- Canonical placement on the actual cached directories is sufficient
for both vertical and arbitrary-line path search. -/
theorem Root.canonical_index {g} (t : Root) (vt : t.Valid g) (bs : Finset (Finset Point)) (c : ℕ) (hc : 0<c) :
    let S := bs.biUnion id
    let I := t.layout.materialize (Snapshot.bucket t.layout bs c)
    I.Ordered S univ ∧ (S.Nonempty → I.Covers S ∅ univ) := by
  let buckets := Snapshot.bucket t.layout bs c
  have inside : ∀ u, buckets u ⊆ bs.biUnion id := by
    intro u p hp
    obtain ⟨B,hB,v,hv,_,mem⟩ := (Snapshot.bucket_mem ..).mp hp
    exact Finset.mem_biUnion.mpr ⟨_,hB,upperVertices_subset _ (mem_upperChain.mp
      ((Snapshot.chunk_member_iff B c hc p).mp ⟨v,hv,mem⟩))⟩
  refine ⟨t.ordered_layout vt buckets _ inside,?_⟩
  intro nonempty
  apply covers_blocks nonempty rfl
  intro B hB ne x
  obtain ⟨p⟩ := Kinetic.rightAnswer_exists B ne x
  obtain ⟨v,hv,mem⟩ := (Snapshot.chunk_member_iff B c hc p.line).mpr
    (mem_upperChain.mpr (p.rightActive.vertex p.stored))
  have within : x ∈ v.range.points := ((blockChunks_valid B c hc).2 v hv).2.2 x |>.mpr ⟨p.line,mem,p.active⟩
  obtain ⟨u,home⟩ := t.home v.range
  obtain ⟨D,site,span⟩ := t.layout.canonical_span v.range (Set.subset_univ _) home
  have stored : p.line ∈ buckets u := (Snapshot.bucket_mem ..).mpr ⟨B,hB,v,hv,home,mem⟩
  exact ⟨p.line,p.stored,p.active,v.range.points,within,t.layout.placed_of_slot buckets site stored span⟩

end DCH.IntervalTree.BTree.Cached
