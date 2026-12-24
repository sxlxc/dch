module

public import DCH.Queries.Incidence
public import DCH.Queries.Separation
import Mathlib.Tactic

/-! Constant-size predicates for the tangent cases of §2.1. Input
points strictly between tied endpoints are returned as edge contacts. -/

@[expose] public section
noncomputable section
namespace DCH.Primal
open Set

namespace Candidate

@[simp] theorem x_first (c : Candidate) : c.x c.face.a = c.upper.a.1 :=
  congrArg Prod.fst (c.frame.cancel' _)

@[simp] theorem x_last (c : Candidate) : c.x c.face.b = c.upper.b.1 :=
  congrArg Prod.fst (c.frame.cancel' _)

def edge (c : Candidate) (q : Point) : Option Face :=
  if c.upper.a.1 < c.x q ∧ c.x q < c.upper.b.1 then some c.face else none

def exterior (c : Candidate) (q : Point) (d : Bool) : Option Face :=
  if (c.x q < c.upper.a.1 ∨ c.upper.b.1 < c.x q) ∧ c.side q c.face.a = d then some c.face else none

def incident (c : Candidate) (q : Point) (d : Bool) : Option Point :=
  if q = c.face.a ∧ q ≠ c.face.b ∧ c.side q c.face.b = d then some c.face.b
  else if q = c.face.b ∧ q ≠ c.face.a ∧ c.side q c.face.a = d then some c.face.a
  else none

theorem Valid.edge_ok {c S q} (h : Valid c S q) {f : Face} (hit : c.edge q = some f) :
    ValidAnswer S (.tangent q) (.edge f) := by
  unfold edge at hit
  split at hit <;> simp_all only [Option.some.injEq,reduceCtorEq]
  next strict =>
    obtain rfl := hit
    have hq := (h.segment_iff h.2).mpr ⟨strict.1.le,strict.2.le⟩
    have a : c.face.a ≠ q := fun eq => strict.1.ne ((x_first _).symm.trans (congrArg c.x eq))
    have b : c.face.b ≠ q := fun eq => strict.2.ne' ((x_last _).symm.trans (congrArg c.x eq))
    have diff : c.face.a ≠ c.face.b := fun eq => (strict.1.trans strict.2).ne
      ((x_first _).symm.trans ((congrArg c.x eq).trans (x_last _)))
    have support := h.contact (h.incidence.mp (left_mem_segment ℝ c.face.a c.face.b)).2
      (right_mem_segment ℝ c.face.a c.face.b) diff
    refine ⟨diff,mem_openSegment_of_ne_left_right a b hq,?_⟩
    cases e : c.side c.face.a c.face.b with
    | false => exact Or.inr (e ▸ support)
    | true => exact Or.inl (e ▸ support)

theorem Valid.exterior_ok {c S q} (h : Valid c S q) {d f} (hit : c.exterior q d = some f) :
    q ∉ convexHull ℝ (S : Set Point) ∧ Contact (convexHull ℝ (S : Set Point)) q f.a d f := by
  unfold exterior at hit
  split at hit <;> simp_all only [Option.some.injEq,reduceCtorEq]
  next test =>
    obtain rfl := hit
    have outside : q ∉ convexHull ℝ (S : Set Point) := by
      intro inK
      obtain ⟨lo,hi⟩ := (h.segment_iff h.2).mp (h.incidence.mpr ⟨inK,h.2⟩)
      rcases test.1 with bad | bad
      · exact bad.not_ge lo
      · exact bad.not_ge hi
    have inK := subset_convexHull ℝ (S : Set Point) h.first
    exact ⟨outside,test.2 ▸ h.contact h.2 (left_mem_segment ..) (fun eq => outside (eq ▸ inK))⟩

private theorem reverse_contact {K q a b d} (h : Contact K q a d ⟨a,b⟩) :
    Contact K q a d ⟨b,a⟩ := by
  rcases h with ⟨ne,mem,side,eq⟩
  exact ⟨ne,segment_symm ℝ a b ▸ mem,side,eq.trans (segment_symm ℝ a b)⟩

theorem Valid.incident_ok {c S q} (h : Valid c S q) {d p} (hit : c.incident q d = some p) :
    p ∈ S ∧ Contact (convexHull ℝ (S : Set Point)) q p d ⟨q,p⟩ := by
  unfold incident at hit
  split at hit
  next a =>
    obtain rfl := Option.some.inj hit
    have hc := a.2.2 ▸ h.contact h.2 (right_mem_segment ..) a.2.1
    exact ⟨h.last,by simpa only [a.1] using hc⟩
  next _ =>
    split at hit
    next b =>
      obtain rfl := Option.some.inj hit
      have hc := b.2.2 ▸ h.contact h.2 (left_mem_segment ..) b.2.1
      refine ⟨h.first,?_⟩
      rw [b.1] at hc ⊢
      exact reverse_contact (b := c.face.b) hc
    next _ => contradiction

theorem Valid.exterior_hit {c S q} (h : Valid c S q) (out : q ∉ convexHull ℝ (S : Set Point))
    {a : Point} (mem : a ∈ segment ℝ c.face.a c.face.b) :
    c.exterior q (c.side q a) = some c.face := by
  have neg : ¬ c.Between q := fun le => out (h.incidence.mp ((h.segment_iff h.2).mpr le)).1
  have bounds := (h.segment_iff (h.incidence.mp mem).2).mp mem
  change c.upper.a.1 ≤ c.x a ∧ c.x a ≤ c.upper.b.1 at bounds
  simp only [Between,not_and_or,not_le] at neg
  have eq : (c.upper.a.1 < c.x q) ↔ c.x a < c.x q := by
    obtain lt | gt := neg <;> constructor <;> intro h <;> linarith
  simp [exterior,side,eq,neg]

theorem Valid.incident_hit {c S q} (h : Valid c S q) (inK : q ∈ convexHull ℝ (S : Set Point))
    (removed : q ∉ convexHull ℝ (↑(S.erase q) : Set Point)) {a : Point}
    (mem : a ∈ segment ℝ c.face.a c.face.b) (ne : q ≠ a) :
    ∃ p, c.incident q (c.side q a) = some p := by
  have qm := h.incidence.mpr ⟨inK,h.2⟩
  have endpoint : q = c.face.a ∨ q = c.face.b := by
    by_contra! neither
    have ha := subset_convexHull ℝ (↑(S.erase q) : Set Point) (Finset.mem_erase.mpr ⟨neither.1.symm,h.first⟩)
    have hb := subset_convexHull ℝ (↑(S.erase q) : Set Point) (Finset.mem_erase.mpr ⟨neither.2.symm,h.last⟩)
    exact removed ((convex_convexHull ℝ _).segment_subset ha hb qm)
  have xa : c.x q ≠ c.x a := fun eq => ne (h.line_injective h.2 (h.incidence.mp mem).2 eq)
  have ⟨lo,hi⟩ := (h.segment_iff (h.incidence.mp mem).2).mp mem
  rcases endpoint with eq | eq
  · have xq := (congrArg c.x eq).trans (x_first _)
    have lt : c.x q < c.x a := lt_of_le_of_ne (xq ▸ lo) xa
    have nb : q ≠ c.face.b := fun e => by
      have := (congrArg c.x e).trans (x_last _); linarith
    have b : ¬ c.upper.b.1 < c.x q := by linarith
    have orient : c.side q c.face.b = c.side q a := by simp [side,b,lt.not_gt]
    exact ⟨c.face.b,ite_eq_left ⟨eq,nb,orient⟩⟩
  · have xq := (congrArg c.x eq).trans (x_last _)
    have lt : c.x a < c.x q := lt_of_le_of_ne (xq ▸ hi) xa.symm
    have na : q ≠ c.face.a := fun e => by
      have := (congrArg c.x e).trans (x_first _); linarith
    have b : c.upper.a.1 < c.x q := lo.trans_lt lt
    have orient : c.side q c.face.a = c.side q a := by simp [side,b,lt]
    exact ⟨c.face.a,(ite_eq_right (fun v => na v.1)).trans (ite_eq_left ⟨eq,na,orient⟩)⟩

end Candidate

end DCH.Primal
