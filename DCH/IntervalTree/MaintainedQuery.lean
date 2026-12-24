module

public import DCH.IntervalTree.AddressQuery
import Mathlib.Tactic

/-! Queries on resident addresses through an epoch, including after
endpoint insertions. The query bound is derived from the block and key
counts and local density, with no assumed secondary history bounds. -/

@[expose] public section
noncomputable section
namespace DCH.IntervalTree.Maintenance
open BTree Parametric Sentinels Kinetic Cslib.Algorithms.Lean Set Envelope
open scoped Classical
variable {H : Type} {D : ℕ → ℕ}

structure Rep (j : ℕ) (hp : VerticalHeap H D) (point : ℕ → Point)
    (bs : Finset (Finset Point)) (activity : ℕ → Set ℝ) (s : State H) : Prop where
  tree : s.endpoints.Valid (degree j)
  bounded : ∀ x ∈ s.endpoints.root.forget.keys, x ∈ Icc (-1) 1
  store : BucketMemory.Valid hp point s.db
  home : s.Canonical
  inj : s.Inj point
  packed : ∃ part : ∀ B, Maintained.Partition B (chunkSize j), s.Origin point bs part
  dense : ∀ u, ¬s.db.links.dirty u
  live : ∀ i u, s.db.links.actual.owner i=some u → point i ∈ bs.biUnion id
  cover : s.Covers activity
  vertices : ∀ B ∈ bs, ∀ p ∈ UpperChain B, ∃ i, point i=p ∧ finite '' Envelope.activity B p ⊆ activity i

theorem Rep.extend {j hp point bs activity s} (hj : 256≤j) (r : Rep (H := H) (D := D) j hp point bs activity s)
    (x : ℝ) (legal : x ∈ Icc (-1) 1) : Rep j hp point bs activity (Maintenance.extend (degree j) hp point s x).ret := by
  let added := (Addressed.add (degree j) x s.endpoints).ret
  let out := (Maintenance.extend (degree j) hp point s x).ret
  have hg := (epoch_parameters hj).1
  have ⟨tree,valid,homes,covers⟩ := extend_ok hg hp point activity s x r.tree r.store r.home r.cover
  have ⟨_,assign,placed⟩ := BucketMemory.splits_ok hp point s.bounds s.db r.store added.2
  have back (i u) (h : out.db.links.canonical.owner i=some u) : ∃ k, s.db.links.canonical.owner i=some k := by
    dsimp only [out,Maintenance.extend] at h
    rw [show (BucketMemory.splits hp point s.bounds s.db _).ret.links.canonical.owner = _ from assign] at h
    cases old : s.db.links.canonical.owner i with
    | none => simp [BucketMemory.finalHome,old] at h
    | some k => exact ⟨k,rfl⟩
  refine ⟨tree,?_,valid,homes,?_,?_,?_,?_,covers,r.vertices⟩
  · intro y mem
    have eq := (Addressed.add_sim (degree j) x s.endpoints).1
    change y ∈ added.1.root.forget.keys at mem; rw [show added.1.root.forget=_ from eq] at mem
    rcases ((Cached.Root.step hg x s.endpoints.root.forget r.tree.1).2.1 y).mp mem with rfl|old
    · exact legal
    · exact r.bounded y old
  · intro i k memI memK same
    obtain ⟨u,uh⟩ := Option.ne_none_iff_exists'.mp memI
    obtain ⟨v,vh⟩ := Option.ne_none_iff_exists'.mp memK
    obtain ⟨_,oldI⟩ := back i u uh
    obtain ⟨_,oldK⟩ := back k v vh
    exact r.inj _ _ (oldI ▸ by simp) (oldK ▸ by simp) same
  · obtain ⟨parts,origin⟩ := r.packed
    refine ⟨parts,fun i u h => ?_⟩
    obtain ⟨k,old⟩ := back i u h
    exact origin i k old
  · intro u; exact BucketMemory.splits_density hp point s.bounds s.db r.store added.2 u (r.dense u)
  · intro i u member
    cases old : s.db.links.actual.owner i with
    | some k => exact r.live _ _ old
    | none =>
      have eq := placed i; simp [old,BucketMemory.touched] at eq
      change (BucketMemory.splits hp point s.bounds s.db added.2).ret.links.actual.owner i = some u at member
      rw [eq] at member; contradiction

private theorem represented (hp : VerticalHeap H D) {point} (s : State H) (l : Layout ℕ) (valid : BucketMemory.Valid hp point s.db)
    (cap : ℕ) (bound : ∀ u, (s.db.heaps u).epoch.history ≤ cap) :
    Resident.Rep hp cap (l.resident fun u => (s.db.heaps u).heap) (l.materialize (BucketMemory.contents s.db)) := by
  induction l with
  | stop => exact .stop
  | slot u t ih => exact .slot (valid.2.1 u).2.2 (bound u) ih
  | cut k l r il ir => exact .cut k il ir

theorem Rep.geometry {j hp point bs activity s} (r : Rep (H := H) (D := D) j hp point bs activity s) :
    let t := (decoded s.endpoints.root.layout).materialize (BucketMemory.contents s.db)
    t.Ordered (bs.biUnion id) univ ∧ ((bs.biUnion id).Nonempty → t.Covers (bs.biUnion id) ∅ univ) := by
  let B := BucketMemory.contents s.db
  let S := bs.biUnion id
  have live (u) : B u ⊆ S := by
    intro p mem; obtain ⟨i,h,rfl⟩ := (r.store.2.2 _ _).mp mem; exact r.live _ _ h
  have ord : (s.endpoints.root.layout.materialize B).Ordered S univ := by
    generalize eq : s.endpoints.root=rt
    cases rt with
    | empty => trivial
    | live h t => exact Addressed.route_ordered t (g := degree j) (n := 2) (by have := r.tree.1; rwa [eq] at this) S B live univ ordConnected_univ (by simp)
  have interior : Inside s.endpoints.root.layout := by
    generalize eq : s.endpoints.root=rt
    cases rt with
    | empty => trivial
    | live h t =>
      have ok := r.tree.1; have bounded := r.bounded; rw [eq] at ok bounded; exact Addressed.route_inside t ok bounded
  refine ⟨by simpa using decode_order s.endpoints.root.layout interior B S univ ord,?_⟩
  intro ne; apply covers_blocks ne rfl
  intro T hT nonempty x
  obtain ⟨a⟩ := rightAnswer_exists T nonempty x
  obtain ⟨i,denote,activityFits⟩ := r.vertices T hT a.line (mem_upperChain.mpr (a.rightActive.vertex a.stored))
  have pin : finite x ∈ activity i := activityFits ⟨x,a.active,rfl⟩
  obtain ⟨_,_,z,site,kept,span⟩ := r.cover i ⟨finite x,pin⟩
  have resident : a.line ∈ B z.addr := (r.store.2.2 _ _).mpr ⟨i,kept,denote⟩
  have placed : (s.endpoints.root.layout.materialize B).Placed a.line z.span := by
    generalize eq : s.endpoints.root=rt at site ⊢
    cases rt with
    | empty => contradiction
    | live h t =>
      have ok := r.tree.1; rw [eq] at ok
      obtain ⟨E,present,fits⟩ := (Addressed.site_slot t ok z site).2 univ (subset_univ _)
      exact (Addressed.route h t).layout.placed_of_slot B present resident fits
  exact ⟨a.line,a.stored,a.active,finite ⁻¹' z.span,span pin,Addressed.decoded_place _ interior B _ z.span placed⟩

theorem Rep.path_budget {j hp point bs activity s} (hj : 256≤j) (r : Rep (H := H) (D := D) j hp point bs activity s)
    (keys : s.endpoints.root.forget.keys.length ≤ 2^(j+6)) (factor : ℕ) :
    ((decoded s.endpoints.root.layout).materialize (BucketMemory.contents s.db)).queryBudget (factor*logBudget (j^4)) ≤ (36*factor+13)*j := by
  rw [decoded_budget]
  let K := factor*logBudget (j^4)
  have scale := epoch_query_work hj keys factor
  apply le_trans _ scale
  have ht := (s.endpoints.root.forget.bounds (epoch_parameters hj).1 r.tree.1).1
  have ok := r.tree.1
  generalize eq : s.endpoints.root=rt at ht ok ⊢
  cases rt with
  | empty => exact Nat.le_add_left 1 _
  | live h t =>
    change h ≤ Nat.log (degree j) (Addressed.keys h t).length+1 at ht
    have room := Nat.mul_le_mul_right (levelCost (degree j) K) (show h+1 ≤ Nat.log (degree j) (Addressed.keys h t).length+2 by omega)
    exact (Addressed.route_budget t ok _ _).trans (Nat.add_le_add_right room 1)

theorem Rep.resident {j hp point bs activity s} (hj : 256≤j) (r : Rep (H := H) (D := D) j hp point bs activity s)
    (few : bs.card ≤ blockCap j) : Resident.Rep hp (j^4)
       ((decoded s.endpoints.root.layout).resident fun u => (s.db.heaps u).heap)
       ((decoded s.endpoints.root.layout).materialize (BucketMemory.contents s.db)) := by
  obtain ⟨part,origin⟩ := r.packed
  exact represented hp s _ r.store _ fun u => secondary_history hj hp s r.tree r.bounded r.home point r.store r.inj bs few part origin u (r.dense u)

theorem vertical {j hp point bs activity s} (hj : 256≤j) (r : Rep (H := H) (D := D) j hp point bs activity s)
    (few : bs.card ≤ blockCap j) (keys : s.endpoints.root.forget.keys.length ≤ 2^(j+6)) (x : ℝ) :
    let out := s.endpoints.root.descend (fun u => hp.vertical (s.db.heaps u).heap x) (lower x) x
    VerticalAnswer (bs.biUnion id) x out.ret ∧ out.time ≤ (36*hp.factor+13)*j := by
  rw [←Addressed.vertical_sim hp.vertical (fun u => (s.db.heaps u).heap)]
  exact ⟨Resident.vertical_ok (r.resident hj few) x r.geometry.1 r.geometry.2,
    (Resident.vertical_path (r.resident hj few) x).2.trans (r.path_budget hj keys hp.factor)⟩

theorem directional {j hp point bs activity s} (hj : 256≤j) (r : Rep (H := H) (D := D) j hp point bs activity s)
    (few : bs.card ≤ blockCap j) (keys : s.endpoints.root.forget.keys.length ≤ 2^(j+6)) (f : H → ℝ → TimeM ℕ (Option Point)) (x : ℝ)
    (call : ∀ {a S n}, hp.rep a S n → n≤j^4 → DirectionalAnswer S x (f a x).ret ∧ (f a x).time≤hp.factor*logBudget (j^4)) :
    let out := s.endpoints.root.descend (fun u => f (s.db.heaps u).heap x) (directedLower x) x
    DirectionalAnswer (bs.biUnion id) x out.ret ∧ out.time ≤ (36*hp.factor+13)*j := by
  rw [←Addressed.directional_sim f (fun u => (s.db.heaps u).heap)]
  have ⟨correct,price⟩ := Resident.directional_ok (r.resident hj few) f x _ call r.geometry.1 r.geometry.2
  exact ⟨correct,price.trans (r.path_budget hj keys hp.factor)⟩

theorem contact {j point bs activity s} (hp : Heap H D) (hj : 256≤j) (r : Rep j hp.toVerticalHeap point bs activity s)
    (few : bs.card ≤ blockCap j) (keys : s.endpoints.root.forget.keys.length ≤ 2^(j+6)) (q : Point) :
    let out := s.endpoints.root.contact (fun u => hp.contact (s.db.heaps u).heap q) q none
    ((Envelope.activity (bs.biUnion id) q).Nonempty → BoundAnswer (bs.biUnion id) q out.ret) ∧ out.time ≤ (36*hp.factor+13)*j := by
  rw [←Addressed.contact_sim hp.contact (fun u => (s.db.heaps u).heap)]
  exact ⟨fun feasible => Resident.contact_ok (r.resident hj few) q r.geometry.1 r.geometry.2 feasible,
    (Resident.contact_cost (r.resident hj few) q none).trans (r.path_budget hj keys hp.factor)⟩

end DCH.IntervalTree.Maintenance
