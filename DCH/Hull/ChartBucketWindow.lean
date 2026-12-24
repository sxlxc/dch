module

public import DCH.Hull.ChartBucketBatch
public import DCH.IntervalTree.WindowCost
public import DCH.Parametric.HistoryProjection
import Mathlib.Tactic

/-! Recover the physical editor's capacity assumptions from a partial
catalog publication. The same projection identifies the exact failed
rows with those of the separated execution used by the barrier proof. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Buckets.Batch
open PointerMachine HeapFrame IntervalTree Parametric Perturb Filter
open IntervalTree.Sentinels.Symbolic (editReal writeAll_real)
open Maintenance Kinetic BTree
open scoped Classical

section
variable {H : Type} {D : ℕ→ℕ}

theorem publication_history {j A} (hj : 256≤j) (hp : VerticalHeap H D)
    (point : ℕ→Point) (tag : Point→ℕ) (s : Maintenance.Mutable H) (v : Sound hp point (degree j) A s)
    (bounded : ∀ x ∈ s.endpoints.root.forget.keys,x ∈ Set.Icc (-1) 1)
    (bs : Finset (Finset Point)) (part : ∀ B,Maintained.Partition B (chunkSize j)) (few : bs.card≤blockCap j)
    (ticket : ∀ p ∈ bs.biUnion id,point (tag p)=p) (pub : SubPublished s A tag (catalogs (catalogsOf bs part)))
    (pool : Finset ℕ) (scope : s.Within pool) (inj : Set.InjOn point pool)
    (es : List Edit) (reg_ : ∀ e ∈ es,e.1 ∈ pool) (good : ∀ e ∈ es,∀ t,e.2=some t → t.Good s)
    (rows : ∀ e ∈ es,∀ t,e.2=some t → mentions tag (catalogs (catalogsOf bs part)) e.1 (projection t)) :
    ∀u,((Maintenance.writeAll hp point s es).ret.db.heaps u).epoch.history≤j^4 := by
  induction es generalizing s A with
  | nil => exact sub_history hj hp point tag s v bounded bs part few ticket pub
  | cons x xs ih =>
    obtain ⟨i,d⟩ := x
    have used := reg_ (i,d) List.mem_cons_self
    have fresh (k) (kept : s.db.links.actual.owner k≠none) (eq : point k=point i) : k=i := by
      obtain ⟨u,hu⟩ := Option.ne_none_iff_exists'.mp kept
      exact inj (scope k u hu) used eq
    have post := write_sound hp point s v i fresh d (good _ List.mem_cons_self)
    have publ := write_sub hp point tag s v _ pub i fresh d (rows _ List.mem_cons_self)
    exact ih _ post bounded publ (write_within hp point s v pool scope i used inj d)
      (fun e he => reg_ e (.tail _ he)) (fun e he => good e (.tail _ he)) (fun e he => rows e (.tail _ he))

theorem failures_project (hp : VerticalHeap H D) (e : Columns.Dictionary.Key ↪o Columns.Dictionary.Key)
    (point : ℕ→Point) (s : Maintenance.Mutable (H×H)) (es : List Edit) :
    failedRows hp (Relabel.point e ∘ point) (Relabel.mutable e s) es =
      failedRows (Relabel.both hp e) point s es := by
  induction es generalizing s with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨i,d⟩ := x
    have same := (Relabel.write_projects hp e point s i d).1
    simp only [failedRows,same,ih]
    rfl
end

/-- The real comparison state carries partial-publication data. It may
still be between retiring old rows and installing new ones. -/
structure Window (c : Config) (epoch : Epoch) (xs : Edits) (η : ℝ) where
  order : Columns.Dictionary.Key ↪o Columns.Dictionary.Key
  shadow : Maintenance.Mutable (Base×Base)
  decoder : ℕ→Point
  tag : Point→ℕ
  state : epoch.real c.tag η=Relabel.mutable order shadow
  point : c.point=Relabel.point order ∘ decoder
  activity : ℕ→Set ℝ
  sound : Sound (Relabel.both baseHeap.toVerticalHeap order) decoder (degree c.exponent) activity shadow
  domain : ∀x∈shadow.endpoints.root.forget.keys,x∈Set.Icc (-1) 1
  blocks : Finset (Finset Point)
  parts : ∀B,Maintained.Partition B (chunkSize c.exponent)
  few : blocks.card≤blockCap c.exponent
  ticket : ∀p∈blocks.biUnion id,decoder (tag p)=p
  published : SubPublished shadow activity tag (catalogs (catalogsOf blocks parts))
  pool : Finset ℕ
  scope : shadow.Within pool
  injective : Set.InjOn decoder pool
  enrolled : ∀e∈xs.map (editReal c.tag η),e.1∈pool
  good : ∀e∈xs.map (editReal c.tag η),∀t,e.2=some t → t.Good shadow
  rows : ∀e∈xs.map (editReal c.tag η),∀t,e.2=some t →
    mentions tag (catalogs (catalogsOf blocks parts)) e.1 (projection t)

variable {c : Config} {epoch : Epoch} {xs : Edits}

def Publication (c : Config) (epoch : Epoch) (xs : Edits) :=
  ∀ᶠ η in PositiveLimit,Nonempty (Window c epoch xs η)

theorem Publication.safe (w : Publication c epoch xs) (large : 256≤c.exponent) :
    Safe c epoch xs := by
  apply safe_of_prefixes
  intro ys zs eq _
  obtain ⟨η,⟨proof⟩,aligned⟩ := (w.and (writeAll_real baseHeap.toVerticalHeap c.point c.tag epoch ys).2).exists
  let edits := ys.map (editReal c.tag η)
  have sub : ∀e∈edits,e∈xs.map (editReal c.tag η) := by
    intro e he
    rw [eq,List.map_append]
    exact List.mem_append_left _ he
  have hist := publication_history large _ _ _ _ proof.sound proof.domain proof.blocks proof.parts
    proof.few proof.ticket proof.published proof.pool proof.scope proof.injective edits
    (fun e he => proof.enrolled e (sub e he)) (fun e he => proof.good e (sub e he))
    (fun e he => proof.rows e (sub e he))
  have matched : (Maintenance.writeAll baseHeap.toVerticalHeap c.point (epoch.real c.tag η) edits).ret=
      (result c epoch ys).real c.tag η := congrArg Cslib.Algorithms.Lean.TimeM.ret aligned
  rw [proof.state,proof.point,(Relabel.writes_projects _ _ _ _ _).1] at matched
  intro u
  have same := congrArg (fun a => (a.db.heaps u).epoch.history) matched
  exact same ▸ hist u

def Window.failed {η : ℝ} (w : Window c epoch xs η) :=
  failedRows (Relabel.both baseHeap.toVerticalHeap w.order) w.decoder w.shadow (xs.map (editReal c.tag η))

theorem shadow_failures (c : Config) (epoch : Epoch) (xs : Edits) :
    ∀ᶠ η in PositiveLimit,∀w : Window c epoch xs η,failures c epoch xs=w.failed := by
  filter_upwards [failures_real c epoch xs] with η exact_
  intro w
  rw [exact_,w.state,w.point,failures_project]
  rfl

end DCH.Primal.Physical.ChartIndex.Buckets.Batch
