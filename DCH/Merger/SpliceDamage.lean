module

public import DCH.Merger.SpliceLocality
public import DCH.Merger.ClippedSite
public import DCH.Merger.FaceCover
public import DCH.Merger.ChangedArc
public import DCH.Merger.RemoveBypasses
import Mathlib.Tactic

/-! Ray incidences damaged by an actual chain splice. Projected shortcut
extents meeting one of the two old finite edges contain one of its endpoint
columns, even when the entire edge lies above the cutting line. -/

@[expose] public section
noncomputable section
namespace DCH.Merger
open Set Overlay
open scoped Classical
variable {S T U : Finset Point} {H : Finset Shortcut}

theorem cut_at_one_endpoint {a b : Point} (edge : Adjacent (upperVertices T) a b)
    {s : Shortcut} {x : ℝ} (span : x ∈ Icc a.1 b.1) (active : x ∈ s.extent (upperClosure T)) :
    a.1 ∈ s.extent (upperClosure T) ∨ b.1 ∈ s.extent (upperClosure T) := by
  have lift (p : Point) (hp : p ∈ upperVertices T) (le : s.height p.1 ≤ p.2) :
      p.1 ∈ s.extent (upperClosure T) := by
    obtain ⟨y,hy,h⟩ := hp.1
    exact ⟨y,le.trans hy,h⟩
  by_cases low : s.height a.1 ≤ a.2
  · exact .inl (lift _ edge.1 low)
  by_cases high : s.height b.1 ≤ b.2
  · exact .inr (lift _ edge.2.1 high)
  have value := (mem_upperClosure_over_edge (p:=(x,s.height x)) edge span).mp active
  obtain ⟨i,j,hi,hj,sum,eq⟩ := chord_graph edge.2.2.1 span
  have ex : i*a.1+j*b.1=x := congrArg Prod.fst eq
  have ey : i*a.2+j*b.2=edgeHeight a b x := congrArg Prod.snd eq
  let m := edgeSlope s.left s.right
  let k := s.left.2-m*s.left.1
  have aff (z : ℝ) : s.height z = m*z+k := by dsimp [m,k,Shortcut.height]; ring
  rw [aff] at low high
  change s.height x ≤ edgeHeight a b x at value
  rw [aff] at value
  let d := min (m*a.1+k-a.2) (m*b.1+k-b.2)
  have pos : 0 < d := lt_min (by linarith) (by linarith)
  have smallA := min_le_left (m*a.1+k-a.2) (m*b.1+k-b.2)
  have smallB := min_le_right (m*a.1+k-a.2) (m*b.1+k-b.2)
  change d ≤ _ at smallA smallB
  have bound := add_le_add (mul_le_mul_of_nonneg_left smallA hi) (mul_le_mul_of_nonneg_left smallB hj)
  exfalso
  nlinarith [show i*(m*a.1)+j*(m*b.1)=m*x by linear_combination m*ex,
    show i*d+j*d=d by linear_combination d*sum,show i*k+j*k=k by linear_combination k*sum]

namespace SpliceView

def anchors (v : SpliceView) : Finset ℝ :=
  {v.old.1,(v.leftEnd.getD v.old).1,(v.rightEnd.getD v.old).1}

def cutsAt (v : SpliceView) (T : Finset Point) (H : Finset Shortcut) :=
  H.filter fun h => ∃ x ∈ v.anchors, x ∈ h.extent (upperClosure T)

theorem cutsAt_card (v : SpliceView) (sep : (H : Set Shortcut).PairwiseDisjoint (fun h => h.extent (upperClosure T))) :
    (v.cutsAt T H).card ≤ 3 := by
  let K := v.cutsAt T H
  have pick (i : K) : ∃ x ∈ v.anchors, x ∈ i.val.extent (upperClosure T) := (Finset.mem_filter.mp i.property).2
  let f (i : K) : v.anchors := ⟨(pick i).choose,(pick i).choose_spec.1⟩
  have inj : Function.Injective f := by
    intro i j he
    by_contra ne
    have nv : i.val ≠ j.val := fun ex => ne (Subtype.ext ex)
    have eq : (pick i).choose = (pick j).choose := congrArg Subtype.val he
    exact Set.disjoint_left.mp (sep (Finset.mem_filter.mp i.property).1 (Finset.mem_filter.mp j.property).1 nv)
      (pick i).choose_spec.2 (eq ▸ (pick j).choose_spec.2)
  have le : K.card ≤ v.anchors.card := by simpa using Fintype.card_le_of_injective f inj
  apply le.trans
  have h₁ := Finset.card_insert_le v.old.1 ({(v.leftEnd.getD v.old).1,(v.rightEnd.getD v.old).1} : Finset ℝ)
  have h₂ := Finset.card_insert_le (v.leftEnd.getD v.old).1 ({(v.rightEnd.getD v.old).1} : Finset ℝ)
  simp only [Finset.card_singleton] at h₂
  unfold anchors
  omega

def InEdit (v : SpliceView) (x : ℝ) : Prop :=
  (∀ l ∈ v.leftEnd, l.1 < x) ∧ (∀ r ∈ v.rightEnd, x < r.1)

theorem Valid.old_vertex {v : SpliceView} (h : v.Valid T U) : v.old ∈ upperVertices T :=
  (h.before.vertices _).mp (by simp [oldList])

theorem Valid.anchor_present {v : SpliceView} (h : v.Valid T U) {p : Point}
    (atEnd : p ∈ v.leftEnd ∨ p ∈ v.rightEnd) : p ∈ upperVertices T ∧ p ∈ upperVertices U := by
  rcases atEnd with l | r
  · change v.leftEnd = some p at l
    exact ⟨(h.before.vertices _).mp (by simp [oldList,l]),(h.after.vertices _).mp (by simp [newList,l])⟩
  · change v.rightEnd = some p at r
    exact ⟨(h.before.vertices _).mp (by simp [oldList,r]),(h.after.vertices _).mp (by simp [newList,r])⟩

private theorem vertex_fibre {p q : Point} (v : p ∈ upperVertices T) (x : q.1 = p.1) :
    q ∈ upperClosure T ↔ q.2 ≤ p.2 := by
  have eq : (p.1,q.2) = q := Prod.ext x.symm rfl
  constructor
  · exact fun h => upperVertex_top v (eq ▸ h)
  · intro y
    obtain ⟨z,hz,mem⟩ := v.1
    exact ⟨z,y.trans hz,x ▸ mem⟩

theorem Valid.lost_in_edit {v : SpliceView} (h : v.Valid T U) (shrink : upperClosure U ⊆ upperClosure T)
    {p : Point} (old : p ∈ frontier (clippedRegion (upperClosure T) H))
    (lost : p ∉ frontier (clippedRegion (upperClosure U) H)) : v.InEdit p.1 := by
  have both {a : Point} (endp : a ∈ v.leftEnd ∨ a ∈ v.rightEnd) (x : p.1 = a.1) : False := by
    obtain ⟨av,bv⟩ := h.anchor_present endp
    have c : IsClosed (clippedRegion (upperClosure T) H) := (isClosed_upperClosure T).inter
      (isClosed_iInter fun s => isClosed_iInter fun _ => s.halfplane_closed)
    have mp := mem_clippedRegion.mp (c.closure_eq ▸ old.1)
    have np := (vertex_fibre bv x).mpr ((vertex_fibre av x).mp mp.1)
    exact lost ⟨subset_closure (mem_clippedRegion.mpr ⟨np,mp.2⟩),
      fun interior => old.2 (interior_mono (clippedRegion_mono shrink H) interior)⟩
  have safe (o : v.Outside p.1) : False := lost ((h.outside_clipped H o).2.2.mp old)
  refine ⟨fun l hl => lt_of_not_ge (fun le => ?_),fun r hr => lt_of_not_ge (fun le => ?_)⟩
  · rcases le.lt_or_eq with lt | eq
    · exact safe (.inl ⟨l,hl,lt⟩)
    · exact both (.inl hl) eq
  · rcases le.lt_or_eq with lt | eq
    · exact safe (.inr ⟨r,hr,lt⟩)
    · exact both (.inr hr) eq.symm

end SpliceView
end DCH.Merger
