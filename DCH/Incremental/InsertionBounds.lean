module

public import DCH.Incremental.Search
import Mathlib.Tactic

/-! Bracket the inserted point and the interval of obsolete vertices.
The surviving old vertices to each side form a prefix and a suffix. -/

@[expose] public section
noncomputable section
namespace DCH.Incremental
open Merger RBTree RBNode

def bracket (T : Tree) (p : Point) : Bracket × ℕ :=
  let (l,m) := boundary true (fun v => decide (key v ≤ p.1)) T
  let (r,n) := boundary false (fun v => decide (p.1 ≤ key v)) T
  ((Fingers.mk (l.map Neighbors.point) (r.map Neighbors.point)).bracket p.1,m+n+1)

theorem bracket_correct {T S} (rep : Rep T S) (p : Point) :
    (bracket T p).1.above p = true ↔ p ∉ upperClosure S := by
  let C := vertexFinset S
  let l := (boundary true (fun v => decide (key v ≤ p.1)) T).1
  let r := (boundary false (fun v => decide (p.1 ≤ key v)) T).1
  have hl : Best true (fun v => decide (key v ≤ p.1)) T l :=
    boundary_spec rep.wf.out.1 _ _ (fun a _ b _ h => by simp only [decide_eq_true_eq]; exact h.le.trans)
  have hr : Best false (fun v => decide (p.1 ≤ key v)) T r :=
    boundary_spec rep.wf.out.1 _ _ (fun a _ b _ h => by simp only [decide_eq_true_eq]; exact fun e => e.trans h.le)
  have points : (C : Set Point) = upperVertices S := by ext; simp [C]
  have hc : upperClosure C = upperClosure S := points ▸ upperClosure_upperVertices S
  have same : (C : Set Point) = upperVertices C := by rw [upperVertices,hc]; exact points
  have vf (v) (h : v ∈ T) : v.point ∈ C := mem_vertexFinset.mpr (rep.valid _ h).vertex
  have every (a) (h : a ∈ C) := rep.complete a (mem_vertexFinset.mp h)
  have valid : (Fingers.mk (l.map Neighbors.point) (r.map Neighbors.point)).Valid C p.1 := by
    constructor
    · obtain ⟨found,best⟩ := hl
      cases eq : l with
      | none =>
        simp [eq] at best
        exact fun q hq => lt_of_not_ge fun he => by obtain ⟨v,hv,rfl⟩ := every q hq; exact (best v hv).not_ge he
      | some v =>
        have h := found v (Option.mem_def.mpr eq)
        refine ⟨vf _ h.1,of_decide_eq_true h.2,?_⟩
        intro q hq he
        obtain ⟨z,hz,rfl⟩ := every q hq
        obtain ⟨b,hb,le⟩ := best z hz (decide_eq_true he)
        exact Option.some.inj (eq.symm.trans (Option.mem_def.mp hb)) ▸ le
    · obtain ⟨found,best⟩ := hr
      cases eq : r with
      | none =>
        simp [eq] at best
        exact fun q hq => lt_of_not_ge fun he => by obtain ⟨v,hv,rfl⟩ := every q hq; exact (best v hv).not_ge he
      | some v =>
        have h := found v (Option.mem_def.mpr eq)
        refine ⟨vf _ h.1,of_decide_eq_true h.2,?_⟩
        intro q hq he
        obtain ⟨z,hz,rfl⟩ := every q hq
        obtain ⟨b,hb,le⟩ := best z hz (decide_eq_true he)
        exact Option.some.inj (eq.symm.trans (Option.mem_def.mp hb)) ▸ le
  rw [← hc]
  exact Bracket.above_iff (Fingers.bracket_valid valid same)

/-- If an old vertex to the left survives, all old vertices farther to
the left survive as well. The strict turns include collinear input ties. -/
theorem surviving_left {S : Finset Point} {a b p : Point}
    (ha : a ∈ upperVertices S) (hb : b ∈ upperVertices (insert p S : Finset Point))
    (order : a.1 < b.1) (left : b.1 < p.1) :
    a ∈ upperVertices (insert p S : Finset Point) := by
  have bmem : b ∈ S := ((Finset.mem_insert.mp (upperVertices_subset _ hb)).resolve_left
    (fun eq => left.ne (congrArg Prod.fst eq)))
  obtain ⟨am,col,turn⟩ := upperVertex_iff_slopes.mp ha
  have mid := upperVertex_slopes hb (Finset.mem_insert_of_mem am) (Finset.mem_insert_self ..) order left
  have slope : edgeSlope a p < edgeSlope a b := by
    unfold edgeSlope at *
    rw [div_lt_div_iff₀ (sub_pos.mpr left) (sub_pos.mpr order)] at mid
    rw [div_lt_div_iff₀ (sub_pos.mpr (order.trans left)) (sub_pos.mpr order)]
    linarith
  apply upperVertex_iff_slopes.mpr
  refine ⟨Finset.mem_insert_of_mem am,?_,?_⟩
  · intro q hq hx ne
    rcases Finset.mem_insert.mp hq with rfl | hq
    · exact ((order.trans left).ne hx.symm).elim
    · exact col _ hq hx ne
  · intro l hl r hr hla har
    have hls : l ∈ S := (Finset.mem_insert.mp hl).resolve_left (fun eq => (order.trans left).asymm (eq ▸ hla))
    rcases Finset.mem_insert.mp hr with rfl | hrs
    · exact slope.trans (turn l hls b bmem hla order)
    · exact turn l hls r hrs hla har

theorem surviving_right {S : Finset Point} {a b p : Point}
    (ha : a ∈ upperVertices S) (hb : b ∈ upperVertices (insert p S : Finset Point))
    (order : b.1 < a.1) (right : p.1 < b.1) :
    a ∈ upperVertices (insert p S : Finset Point) := by
  apply reflect_upperVertex_iff.mp
  rw [Finset.image_insert]
  apply surviving_left (b := reflectX b) (p := reflectX p) (reflect_upperVertex ha) (by simpa only [← Finset.image_insert] using reflect_upperVertex hb)
    (neg_lt_neg order) (neg_lt_neg right)

def keep (left : Bool) (p : Point) (v : Neighbors) : Bool :=
  (if left then decide (key v < p.1) else decide (p.1 < key v)) && v.withSingleton p

theorem keep_iff {T S} (rep : Rep T S) {p : Point} (fresh : p ∉ S) (side : Bool)
    {v : Neighbors} (hv : v ∈ T) :
    keep side p v = true ↔ (if side then key v < p.1 else p.1 < key v) ∧
      v.point ∈ upperVertices (insert p S : Finset Point) := by
  cases side <;> simp [keep,(rep.valid _ hv).withSingleton_correct p fresh]

theorem keep_best {T S} (rep : Rep T S) {p : Point} (fresh : p ∉ S) (side : Bool) :
    Best side (keep side p) T (boundary side (keep side p) T).1 := by
  apply boundary_spec rep.wf.out.1
  intro a ha b hb h
  cases side <;> simp only [keep_iff rep fresh _ ha,keep_iff rep fresh _ hb, Bool.false_eq_true,reduceIte]
  · exact fun ⟨le,v⟩ => ⟨le.trans h, surviving_right (rep.valid _ hb).vertex v h le⟩
  · exact fun ⟨le,v⟩ => ⟨h.trans le, surviving_left (rep.valid _ ha).vertex v h le⟩

end DCH.Incremental
