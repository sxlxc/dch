module

public import DCH.Parametric.GlobalUpdates

/-! Relative to the epoch ticket interpretation, all historical query
and storage guarantees hold at every state of the doubling construction. -/

@[expose] public section
noncomputable section
namespace DCH.Parametric.Outer.Catalog.Historical
open Kinetic IntervalTree Cslib.Algorithms.Lean
open scoped Classical
variable {σ : Type} {ops : Merger.Operations σ} {rep : σ → Merger.Inputs → Merger.LocatorTable → Prop}
  {φ : σ → ℕ} {C : ℕ} {V : Type} {E : ℕ→ℕ} {hs : Merger.Spec ops rep φ C} {hp : VerticalHeap V E}
  {point : ℕ→Point} {tag : Point→ℕ} {U : Set Point}

def words (s : Historical hs hp point tag U) := s.phase.data.words+4*s.phase.index.size+8

theorem words_bound (s : Historical hs hp point tag U) :
    s.words≤(storageFactor hs hp*(2^256+3)+12)*(1+s.history) := by
  obtain ⟨d,k,r⟩ := s.phase.reached
  have pay := r.space s.large
  have cap : 2^s.exponent≤2^256+s.history := s.exponent_eq ▸ epochIndex_space _
  have cost : s.phase.count+2^s.exponent+1≤(2^256+3)*(1+s.history) := by
    have b := s.bound; have p : 0≤2^256*s.history := Nat.zero_le _
    nlinarith only [cap,b,p,Nat.zero_le s.history]
  have sub := Nat.mul_le_mul_left (storageFactor hs hp) cost
  change s.phase.data.words≤storageFactor hs hp*(s.phase.count+2^s.exponent+1) at pay
  have map : s.phase.index.size≤s.history := s.phase.size.trans s.bound
  unfold words;nlinarith only [pay,sub,map,Nat.zero_le s.history]

def queryFactor (hp : VerticalHeap V E) := 257*(36*hp.factor+13)

theorem query_bound (s : Historical hs hp point tag U) : (36*hp.factor+13)*s.exponent≤queryFactor hp*logBudget s.history := by
  have bound : s.exponent≤257*logBudget s.history := s.exponent_eq.le.trans ((Nat.le_succ _).trans (epochIndex_log _))
  exact (Nat.mul_le_mul_left _ bound).trans_eq (by unfold queryFactor;ring)

def vertical (s : Historical hs hp point tag U) (x : ℝ) :=
  s.phase.data.index.endpoints.root.descend (fun u => hp.vertical (s.phase.data.index.db.heaps u).heap x) (lower x) x

theorem vertical_ok (s : Historical hs hp point tag U) (x : ℝ) :
    VerticalAnswer s.live x (s.vertical x).ret ∧ (s.vertical x).time≤queryFactor hp*logBudget s.history := by
  obtain ⟨d,k,r⟩ := s.phase.reached
  obtain ⟨ans,work⟩ := r.vertical s.large x
  exact ⟨ans,work.trans s.query_bound⟩

def directed (s : Historical hs hp point tag U) (x : ℝ) :=
  s.phase.data.index.endpoints.root.descend (fun u => hp.vertical (s.phase.data.index.db.heaps u).heap x) (directedLower x) x

theorem directed_ok (s : Historical hs hp point tag U)
    (dir : ∀ {v S n},hp.rep v S n → ∀ x,DirectionalAnswer S x (hp.vertical v x).ret) (x : ℝ) :
    DirectionalAnswer s.live x (s.directed x).ret ∧ (s.directed x).time≤queryFactor hp*logBudget s.history := by
  obtain ⟨d,k,r⟩ := s.phase.reached
  obtain ⟨ans,work⟩ := r.directional s.large hp.vertical x (fun ok bound =>
    ⟨dir ok _,(hp.vertical_ok ok x).2.trans (Nat.mul_le_mul_left _ (Rebuild.logBudget_mono bound))⟩)
  exact ⟨ans,work.trans s.query_bound⟩

def contact (hp : Heap V E) (s : Historical hs hp.toVerticalHeap point tag U) (q : Point) :=
  s.phase.data.index.endpoints.root.contact (fun u => hp.contact (s.phase.data.index.db.heaps u).heap q) q none

theorem contact_ok (hp : Heap V E) (s : Historical hs hp.toVerticalHeap point tag U) (q : Point) :
    ((Envelope.activity s.live q).Nonempty → BoundAnswer s.live q (contact hp s q).ret) ∧
    (contact hp s q).time≤queryFactor hp.toVerticalHeap*logBudget s.history := by
  obtain ⟨d,k,r⟩ := s.phase.reached
  obtain ⟨ans,work⟩ := r.contact hp s.large q
  exact ⟨ans,work.trans s.query_bound⟩

end DCH.Parametric.Outer.Catalog.Historical
