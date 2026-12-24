module

public import DCH.Parametric.SymbolicComparison
public import DCH.IntervalTree.SymbolicQuery
import Mathlib.Tactic

/-! The projected resident heaps answer physical, original-coordinate
queries. The geometric premise describes the ordinary separated shadow
at arbitrarily small positive specializations of the very same state. -/

@[expose] public section
noncomputable section
namespace DCH.IntervalTree.Sentinels.Symbolic
open Parametric Perturb Filter Kinetic BTree Cslib.Algorithms.Lean Set
open scoped Classical

theorem store_contents {H : Type} (e : Columns.Dictionary.Key ↪o Columns.Dictionary.Key) (s : SecondaryStore.State (H×H)) :
    Columns.Dictionary.contents (Relabel.store e s).members = (Columns.Dictionary.contents s.members).image (Relabel.point e) := by
  have eq := congrArg TimeM.ret (Relabel.collect_map e s.members [])
  simp only [List.map_nil] at eq
  rw [(SecondaryStore.collect_spec _ []).1,(SecondaryStore.collect_spec _ []).1] at eq
  simp only [List.append_nil] at eq
  have result := congrArg List.toFinset eq
  have mapped {α β : Type} [DecidableEq α] [DecidableEq β] (f : α→β) (xs : List α) : (xs.map f).toFinset=xs.toFinset.image f := by
    ext b;simp
  simpa only [Columns.Dictionary.contents,mapped,Relabel.store] using result

theorem MovingIndex.budget_same (t : IntervalTree.MovingIndex) (v : Point→Point) (η : ℝ) (k : ℕ) :
    t.nominal.queryBudget k=(t.specialize v η).queryBudget k := by
  induction t <;> simp_all [IntervalTree.MovingIndex.nominal,IntervalTree.MovingIndex.specialize,Index.queryBudget]

structure Witness {H : Type} {D : ℕ→ℕ} (j : ℕ) (hp : VerticalHeap H D) (S : Finset Point)
    (tag : Point→ℕ) (s : Symbolic.Mutable H) (η : ℝ) where
  order : Columns.Dictionary.Key ≃o Columns.Dictionary.Key
  inverse : ∀ p∈S,inversePoint order p=lift (serialError tag) η p
  shadow : Maintenance.Mutable (H×H)
  state : s.real tag η=Relabel.mutable order.toOrderEmbedding shadow
  decoder : ℕ→Point
  blocks : Finset (Finset Point)
  activity : ℕ→Set ℝ
  rep : Maintenance.Rep j (Relabel.both hp order.toOrderEmbedding) decoder blocks activity shadow.toState
  lines : blocks.biUnion id=S.image (lift (serialError tag) η)
  count : blocks.card≤blockCap j
  keys : shadow.endpoints.root.forget.keys.length≤2^(j+6)

structure QueryRep {H : Type} {D : ℕ→ℕ} (j : ℕ) (hp : VerticalHeap H D) (S : Finset Point)
    (tag : Point→ℕ) (s : Symbolic.Mutable H) : Prop where
  geometry : LimitQuery S ((decoded (s.tree.root.real tag 0).layout).materialize (BucketMemory.contents s.db))
  residents : Resident.Rep hp (j^4) ((decoded (s.tree.root.real tag 0).layout).resident fun u => (s.db.heaps u).heap)
    ((decoded (s.tree.root.real tag 0).layout).materialize (BucketMemory.contents s.db))
  budget : ∀ f, ((decoded (s.tree.root.real tag 0).layout).materialize (BucketMemory.contents s.db)).queryBudget
    (f*logBudget (j^4))≤(36*f+13)*j

private theorem represented {H D} (hp : VerticalHeap H D) (l : Layout ℕ) (s : BucketMemory.State H) (cap : ℕ)
    (valid : ∀ u,hp.rep (s.heaps u).heap (BucketMemory.contents s u) (s.heaps u).epoch.history)
    (bounds : ∀ u,(s.heaps u).epoch.history≤cap) :
    Resident.Rep hp cap (l.resident fun u => (s.heaps u).heap) (l.materialize (BucketMemory.contents s)) := by
  induction l with
  | stop => exact .stop
  | slot u t ih => exact .slot (valid u) (bounds u) ih
  | cut c l r il ir => exact .cut _ il ir

theorem of_shadow {H D j hp S tag s} (big : 256≤j)
    (has : ∀ᶠ η in PositiveLimit, Nonempty (Witness (H:=H) (D:=D) j hp S tag s η)) : QueryRep j hp S tag s := by
  let T := s.tree.root.moving tag (BucketMemory.contents s.db)
  let v := lift (serialError tag)
  have proof (η) (w : Witness j hp S tag s η) :
      T.specialize (v η) η=(decoded w.shadow.endpoints.root.layout).materialize (BucketMemory.contents w.shadow.db) ∧
      (∀ u,hp.rep (s.db.heaps u).heap (BucketMemory.contents s.db u) (s.db.heaps u).epoch.history) ∧
      (∀ u,(s.db.heaps u).epoch.history≤j^4) := by
    let e := w.order.toOrderEmbedding
    have rt : s.tree.root.real tag η=w.shadow.endpoints.root := congrArg (fun a => a.endpoints.root) w.state
    have db : s.db=Relabel.buckets e w.shadow.db := congrArg (fun a => a.db) w.state
    have sets (u) : BucketMemory.contents s.db u=(BucketMemory.contents w.shadow.db u).image (Relabel.point e) := by
      rw [db];exact store_contents e _
    have shapes (u) : (BucketMemory.contents s.db u).image (v η)=BucketMemory.contents w.shadow.db u := by
      rw [sets u,Finset.image_image]
      trans (BucketMemory.contents w.shadow.db u).image id
      · apply Finset.image_congr; intro a ma
        obtain ⟨i,own,rfl⟩ := (w.rep.store.2.2 _ _).mp ma
        obtain ⟨p,mp,equal⟩ := Finset.mem_image.mp (w.lines ▸ w.rep.live _ _ own)
        have inv := (relabel_inverse w.order p).symm.trans (congrArg (Relabel.point e) (w.inverse p mp))
        change p=Relabel.point e (v η p) at inv
        change v η (Relabel.point e (w.decoder i))=w.decoder i;rw [←equal,←inv]
      · simp
    refine ⟨?_,?_,?_⟩
    · change (s.tree.root.moving tag _).specialize _ _=_
      rw [Root.layout_specialize,rt,funext shapes]
    · intro u
      rw [sets u,db];exact (w.rep.store.2.1 u).2.2.1
    · intro u;rw [db]
      obtain ⟨parts,origin⟩ := w.rep.packed
      exact Maintenance.secondary_history big _ _ w.rep.tree w.rep.bounded w.rep.home _ w.rep.store w.rep.inj _ w.count parts origin _ (w.rep.dense u)
  obtain ⟨η,⟨w⟩⟩ := has.exists
  obtain ⟨same,ok,bounds⟩ := proof η w
  have geom : LimitQuery S T.nominal := IntervalTree.MovingIndex.query (tag:=tag) (by
    filter_upwards [has] with θ ⟨other⟩
    dsimp only
    change (T.specialize (v θ) θ).Ordered (S.image (v θ)) univ ∧ ((S.image (v θ)).Nonempty → (T.specialize (v θ) θ).Covers (S.image (v θ)) ∅ univ)
    rw [(proof θ other).1,←other.lines]
    exact other.rep.geometry)
  have nom := Root.layout_nominal s.tree.root tag (BucketMemory.contents s.db)
  change T.nominal=_ at nom
  refine ⟨nom ▸ geom,represented hp _ _ _ ok bounds,fun f => ?_⟩
  rw [←nom,MovingIndex.budget_same T (v η) η,same]
  exact w.rep.path_budget big w.keys f

theorem QueryRep.vertical {H D j hp S tag s} (r : QueryRep (H:=H) (D:=D) j hp S tag s) (x : ℝ) :
    let out := s.tree.root.descend (fun u => hp.vertical (s.db.heaps u).heap x) (IntervalTree.lower x) x
    VerticalAnswer S x out.ret ∧ out.time≤40*((36*hp.factor+13)*j) := by
  have ⟨a,t⟩ := Resident.vertical_path r.residents x
  have ⟨eq,tm⟩ := s.tree.root.descend_nominal tag (fun u => hp.vertical (s.db.heaps u).heap x) (IntervalTree.lower x) x
  rw [←Addressed.vertical_sim hp.vertical (fun u => (s.db.heaps u).heap)] at eq tm
  exact ⟨eq ▸ r.geometry.vertical a,tm.trans (Nat.mul_le_mul_left _ (t.trans (r.budget _)))⟩

theorem QueryRep.directional {H D j hp S tag s} (r : QueryRep (H:=H) (D:=D) j hp S tag s)
    (f : H→ℝ→TimeM ℕ (Option Point)) (x : ℝ)
    (call : ∀ {a B n}, hp.rep a B n → n≤j^4 → DirectionalAnswer B x (f a x).ret ∧ (f a x).time≤hp.factor*logBudget (j^4)) :
    let out := s.tree.root.descend (fun u => f (s.db.heaps u).heap x) (directedLower x) x
    DirectionalAnswer S x out.ret ∧ out.time≤40*((36*hp.factor+13)*j) := by
  have ⟨a,t⟩ := Resident.directional_path r.residents f x _ call
  have ⟨eq,tm⟩ := s.tree.root.descend_nominal tag (fun u => f (s.db.heaps u).heap x) (directedLower x) x
  rw [←Addressed.directional_sim f (fun u => (s.db.heaps u).heap)] at eq tm
  exact ⟨eq ▸ r.geometry.directional a,tm.trans (Nat.mul_le_mul_left _ (t.trans (r.budget _)))⟩

theorem QueryRep.contact {H D j} {hp : Heap H D} {S tag s} (r : QueryRep j hp.toVerticalHeap S tag s)
    (q : Point) :
    let out := s.tree.root.contact (fun u => hp.contact (s.db.heaps u).heap q) q none
    ((Envelope.activity S q).Nonempty → BoundAnswer S q out.ret) ∧ out.time≤40*((36*hp.factor+13)*j) := by
  have t := Resident.contact_cost (hp:=hp) r.residents q none
  have ⟨eq,tm⟩ := s.tree.root.contact_nominal tag (fun u => hp.contact (s.db.heaps u).heap q) q none
  rw [←Addressed.contact_sim hp.contact (fun u => (s.db.heaps u).heap)] at eq tm
  exact ⟨fun feas => eq ▸ r.geometry.contact (hp:=hp) r.residents q feas,tm.trans (Nat.mul_le_mul_left _ (t.trans (r.budget _)))⟩

end DCH.IntervalTree.Sentinels.Symbolic
