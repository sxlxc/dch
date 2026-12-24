module

public import DCH.IntervalTree.Reports
import Mathlib.Tactic

/-! Worst-case path queries on an actual resident tree built from its
block-envelope streams. Building the epoch supplies the geometric cover,
the populated heaps and the per-node historical size bound. -/

@[expose] public section
noncomputable section
namespace DCH.IntervalTree
open Cslib.Algorithms.Lean Parametric BTree Kinetic Set
open scoped Classical

def Resident.map {H A : Type} (f : H → A) : Resident H → Resident A
  | .stop => .stop
  | .slot h s => .slot (f h) (s.map f)
  | .cut k l r => .cut k (l.map f) (r.map f)

theorem Resident.map_vertical {H A : Type} (s : Resident H) (f : H → A) (v : A → ℝ → TimeM ℕ (Option Point)) (x : ℝ) :
    (s.map f).vertical v x = s.vertical (v ∘ f) x := by
  induction s <;> simp_all [map,vertical,Function.comp_def]

theorem Resident.map_contact {H A : Type} (s : Resident H) (f : H → A) (v : A → Point → TimeM ℕ (Option Point))
    (q : Point) (a : Option Point) : (s.map f).contact v q a = s.contact (v ∘ f) q a := by
  induction s generalizing a <;> simp_all [map,contact,Function.comp_def]

theorem Resident.map_directional {H A : Type} (s : Resident H) (f : H → A) (v : A → ℝ → TimeM ℕ (Option Point))
    (x : ℝ) : (s.map f).directional v x = s.directional (v ∘ f) x := by
  induction s <;> simp_all [map,directional,Function.comp_def]

namespace Seed
variable {H : Type} {D : ℕ → ℕ}

def layout (g : ℕ) (rs : List Install.Report) : Layout NodeName :=
  Sentinels.decoded (Sentinels.tree g (Install.addressStream rs)).ret.layout

def populate (hp : VerticalHeap H D) (g : ℕ) (rs : List Install.Report) :=
  Install.run hp ((layout g rs).resident fun _ => SecondaryStore.empty hp) rs

def table (hp : VerticalHeap H D) (g : ℕ) (rs : List Install.Report) :=
  Install.advance hp (layout g rs) (fun _ => SecondaryStore.empty hp) rs

theorem populated {g} (hg : 2≤g) (hp : VerticalHeap H D) (bs : Finset (Finset Point)) (h : ℕ) :
    let rs := Install.reports bs h
    let l := layout g rs
    let m := table hp g rs
    (populate hp g rs).ret = l.resident m ∧ Install.OK hp m ∧
      ∀ u, Install.contents m u = Snapshot.bucket l bs h u := by
  let rs := Install.reports bs h
  let l := layout g rs
  let t := (Sentinels.tree g (Install.addressStream rs)).ret
  have unique : l.names.Nodup := by
    change (Sentinels.decoded t.layout).names.Nodup; rw [Sentinels.decoded_names]; exact t.names_unique (Sentinels.tree_keys hg _).1
  have ⟨state,valid,changed⟩ := Install.run_correct hp l unique (fun _ => SecondaryStore.empty hp) (fun _ => SecondaryStore.empty_ok hp) rs
  refine ⟨state,valid,fun u => ?_⟩
  have result := changed u
  change _ = ∅ ∪ _ at result
  rw [Finset.empty_union,Install.reports_contents] at result
  exact result

private theorem buildRep {ν : Type*} (hp : VerticalHeap H D) (l : Layout ν) (m : ν → SecondaryStore.State H)
    (ok : Install.OK hp m) (B : ν → Finset Point) (same : ∀ u, Install.contents m u = B u)
    (cap : ℕ) (bound : ∀ u, (m u).epoch.history ≤ cap) :
    Resident.Rep hp cap ((l.resident m).map SecondaryStore.State.heap) (l.materialize B) := by
  induction l with
  | stop => exact .stop
  | slot u s ih => exact .slot (same u ▸ (ok u).2.2) (bound u) ih
  | cut k l r il ir => exact .cut k il ir

theorem represents {j : ℕ} (hj : 256≤j) (hp : VerticalHeap H D) (bs : Finset (Finset Point)) (few : bs.card ≤ blockCap j) :
    let h := chunkSize j
    let rs := Install.reports bs h
    let l := layout (degree j) rs
    let buckets := Snapshot.bucket l bs h
    let s := (populate hp (degree j) rs).ret
    Resident.Rep hp (j^4) (s.map SecondaryStore.State.heap) (l.materialize buckets) ∧
      (l.materialize buckets).Ordered (bs.biUnion id) univ ∧
      ((bs.biUnion id).Nonempty → (l.materialize buckets).Covers (bs.biUnion id) ∅ univ) := by
  let h := chunkSize j
  let g := degree j
  let rs := Install.reports bs h
  let m := table hp g rs
  obtain ⟨deg,_,pos,_,cap⟩ := epoch_parameters hj
  obtain ⟨state,valid,change⟩ := populated deg hp bs h
  change (populate hp g rs).ret = _ at state
  refine ⟨?_,Sentinels.canonical_index deg (Install.addressStream rs) bs h pos⟩
  rw [state]
  apply buildRep hp _ m valid _ change
  intro u
  have localSize := Sentinels.bucket_count deg bs h pos (Install.addressStream rs) (Install.endpoints_present bs h) u
  change (Snapshot.bucket (layout g rs) bs h u).card ≤ _ at localSize
  have pop : (m u).epoch.live = (Snapshot.bucket (layout g rs) bs h u).card :=
    (valid u).2.1.symm.trans (congrArg Finset.card (change u))
  have scale := Nat.mul_le_mul_right (2*(2*g)*(2*h)) few
  apply (m u).epoch.density.trans
  rw [pop]
  have price := Nat.mul_le_mul_left 2 (localSize.trans scale)
  change 8*blockCap j*(2*g)*(2*h) ≤ j^4 at cap
  nlinarith

theorem work {j : ℕ} (hj : 256≤j) (bs : Finset (Finset Point)) (mass : ∑ B ∈ bs, B.card ≤ 2^(j+1)) (factor : ℕ) :
    let h := chunkSize j
    let rs := Install.reports bs h
    let l := layout (degree j) rs
    (l.materialize (Snapshot.bucket l bs h)).queryBudget (factor*logBudget (j^4)) ≤ (36*factor+13)*j := by
  let h := chunkSize j
  let g := degree j
  let rs := Install.reports bs h
  let xs := Install.addressStream rs
  let t := (Sentinels.tree g xs).ret
  have ⟨deg,_,pos,_,_⟩ := epoch_parameters hj
  have reps := Install.reports_bounds bs h pos
  have count := (Install.addressStream_size rs).trans (Nat.mul_le_mul_left 2 (reps.2.1.trans (reps.2.2.trans mass)))
  have unique := Cached.Root.run_size deg ((xs.map Sentinels.finite)++[-1,1])
  change t.keys.length ≤ _ at unique
  simp only [List.length_append,List.length_map,List.length_cons,List.length_nil] at unique
  change xs.length ≤ _ at count
  have cap : t.keys.length ≤ 2^(j+6) := by
    rw [show j+6 = j+1+5 by omega,pow_add]
    have : 1 ≤ 2^(j+1) := Nat.one_le_pow _ _ (by decide)
    omega
  change ((Sentinels.decoded t.layout).materialize _).queryBudget _ ≤ _
  rw [Sentinels.decoded_budget]
  exact (t.query_budget deg (Sentinels.tree_keys deg xs).1 _ _).trans (epoch_query_work hj cap factor)

/-- The vertical-only version of the seed construction has the original
Theorem 8 hypothesis on secondary queries. -/
theorem vertical {j : ℕ} (hj : 256≤j) (hp : VerticalHeap H D) (bs : Finset (Finset Point))
    (few : bs.card ≤ blockCap j) (mass : ∑ B ∈ bs, B.card ≤ 2^(j+1)) (x : ℝ) :
    let s := (populate hp (degree j) (Install.reports bs (chunkSize j))).ret
    VerticalAnswer (bs.biUnion id) x (s.vertical (hp.vertical ∘ SecondaryStore.State.heap) x).ret ∧
      (s.vertical (hp.vertical ∘ SecondaryStore.State.heap) x).time ≤ (36*hp.factor+13)*j := by
  obtain ⟨rep,ord,cov⟩ := represents hj hp bs few
  dsimp only
  rw [←Resident.map_vertical]
  exact ⟨Resident.vertical_ok rep x ord cov,(Resident.vertical_path rep x).2.trans (work hj bs mass hp.factor)⟩

/-- Both query operations read the actual resulting store. No query
traverses or rebuilds the tree to extract its heap fields. -/
theorem queries {j : ℕ} (hj : 256≤j) (hp : Heap H D) (bs : Finset (Finset Point)) (few : bs.card ≤ blockCap j)
    (mass : ∑ B ∈ bs, B.card ≤ 2^(j+1)) :
    let rs := Install.reports bs (chunkSize j)
    let S := bs.biUnion id
    let s := (populate hp.toVerticalHeap (degree j) rs).ret
    (∀ x, VerticalAnswer S x (s.vertical (hp.vertical ∘ SecondaryStore.State.heap) x).ret ∧
      (s.vertical (hp.vertical ∘ SecondaryStore.State.heap) x).time ≤ (36*hp.factor+13)*j) ∧
    (∀ q, ((Envelope.activity S q).Nonempty → BoundAnswer S q (s.contact (hp.contact ∘ SecondaryStore.State.heap) q none).ret) ∧
      (s.contact (hp.contact ∘ SecondaryStore.State.heap) q none).time ≤ (36*hp.factor+13)*j) := by
  obtain ⟨rep,ord,cov⟩ := represents hj hp.toVerticalHeap bs few
  have budget := work hj bs mass hp.factor
  constructor
  · intro x
    rw [←Resident.map_vertical]
    exact ⟨Resident.vertical_ok rep x ord cov, (Resident.vertical_path rep x).2.trans budget⟩
  · intro q
    rw [←Resident.map_contact]
    exact ⟨Resident.contact_ok (hp:=hp) rep q ord cov,(Resident.contact_cost (hp:=hp) rep q none).trans budget⟩

theorem directional {j : ℕ} (hj : 256≤j) (hp : VerticalHeap H D) (bs : Finset (Finset Point)) (few : bs.card ≤ blockCap j)
    (mass : ∑ B ∈ bs, B.card ≤ 2^(j+1)) (f : H → ℝ → TimeM ℕ (Option Point)) (factor : ℕ)
    (local_ok : ∀ {k B n}, hp.rep k B n → ∀ x, DirectionalAnswer B x (f k x).ret ∧ (f k x).time ≤ factor*logBudget n) (x : ℝ) :
    let rs := Install.reports bs (chunkSize j)
    let s := (populate hp (degree j) rs).ret
    DirectionalAnswer (bs.biUnion id) x (s.directional (f ∘ SecondaryStore.State.heap) x).ret ∧
      (s.directional (f ∘ SecondaryStore.State.heap) x).time ≤ (36*factor+13)*j := by
  obtain ⟨rep,ord,cov⟩ := represents hj hp bs few
  dsimp only
  rw [←Resident.map_directional]
  have ⟨ans,price⟩ := Resident.directional_ok rep f x (factor*logBudget (j^4)) (fun hr small =>
    ⟨(local_ok hr x).1,(local_ok hr x).2.trans (Nat.mul_le_mul_left factor (Rebuild.logBudget_mono small))⟩) ord cov
  exact ⟨ans,price.trans (work hj bs mass factor)⟩

end Seed
end DCH.IntervalTree
