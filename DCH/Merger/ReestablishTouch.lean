module

public import DCH.Merger.ReestablishExterior
import Mathlib.Tactic

/-! Endpoint-only separation can include an entire common downward ray.
The ordered domains persist as either hull shrinks. Two cached tip records
therefore suffice to reestablish both directional certificates again. -/

@[expose] public section
noncomputable section
namespace DCH.Merger.Reestablish
open Set Overlay
open scoped Classical

/-- The rightmost column of the first chain is at or left of the leftmost
column of the second chain. This also covers either empty chain. -/
def Before (S T : Finset Point) :=
  ∀ x y, Spans (UpperChain S) x → Spans (UpperChain T) y → x≤y

theorem span_shrink {S T : Finset Point} (shrunk : upperClosure T⊆upperClosure S) {x : ℝ}
    (inside : Spans (UpperChain T) x) : Spans (UpperChain S) x :=
  (closure_iff_roof.mp (shrunk ((closure_iff_roof (p:=(x,roof (UpperChain T) x))).mpr ⟨inside,le_rfl⟩))).1

theorem Before.shrink {S T U V : Finset Point} (s : Before S T)
    (left : upperClosure U⊆upperClosure S) (right : upperClosure V⊆upperClosure T) : Before U V :=
  fun x y hx hy => s x y (span_shrink left hx) (span_shrink right hy)

private theorem chain_span {S : Finset Point} {p} (h : p∈UpperChain S) : Spans (UpperChain S) p.1 :=
  ⟨⟨p,h,le_rfl⟩,p,h,le_rfl⟩

private theorem gaps {S T : Finset Point} (ord : Before S T) {x} (one : Spans (UpperChain S) x)
    (two : Spans (UpperChain T) x) : ¬InnerSpan (UpperChain S) x ∧ ¬InnerSpan (UpperChain T) x := by
  constructor
  · rintro ⟨_,q,hq,lt⟩;exact lt.not_ge (ord q.1 x (chain_span hq) two)
  · rintro ⟨⟨q,hq,lt⟩,_⟩;exact lt.not_ge (ord x q.1 one (chain_span hq))

private theorem side_span {S : Finset Point} {p : Point} (s : p∈upperHull S) :
    Spans (UpperChain S) p.1 ∧ p.2≤roof (UpperChain S) p.1 := by
  have closed := frontier_subset_closure s
  rw [(isClosed_upperClosure S).closure_eq] at closed
  exact closure_iff_roof.mp closed

theorem Before.maximal {S T : Finset Point} (ord : Before S T) (H K : Finset Shortcut) :
    PointCertificate.Maximal (∅ : Finset (PointCertificate S T H)) ∧ PointCertificate.Maximal (∅ : Finset (PointCertificate T S K)) := by
  refine ⟨⟨by simp,fun c => False.elim ?_⟩,⟨by simp,fun c => False.elim ?_⟩⟩
  · have inside := (interior_iff_roof.mp (interior_mono (show clippedRegion (upperClosure T) H⊆upperClosure T from inter_subset_left) c.inside)).1
    obtain ⟨q,hq,lt⟩ := inside.1
    exact lt.not_ge (ord _ _ (closure_iff_roof.mp c.rays.vertex.1).1 (chain_span hq))
  · have inside := (interior_iff_roof.mp (interior_mono (show clippedRegion (upperClosure S) K⊆upperClosure S from inter_subset_left) c.inside)).1
    obtain ⟨q,hq,lt⟩ := inside.2
    exact lt.not_ge (ord _ _ (chain_span hq) (closure_iff_roof.mp c.rays.vertex.1).1)

def endReport (last first : Option Point) : List EqualityPiece :=
  (do let a ← last; let b ← first;rayRay a b).toList

/-- The full common upper boundary for weakly separated domains, including
the singleton and equal-tip cases. Each output description uses at most
one ray. -/
theorem Before.report {S T : Finset Point} (ord : Before S T) (p : Point) :
    (∃ e∈endReport (endpoint (UpperChain S) false) (endpoint (UpperChain T) true),e.On p) ↔ p∈upperHull S ∧ p∈upperHull T := by
  have back (a b : Point) (tipA : endpoint (UpperChain S) false=some a) (tipB : endpoint (UpperChain T) true=some b)
      (left : Ray a p) (right : Ray b p) : p∈upperHull S ∧ p∈upperHull T := by
    have x := (endpoint_spec _ _).mp tipA
    have y := (endpoint_spec _ _).mp tipB
    have s := left.1 ▸ chain_span (mem_upperChain.mpr x.1)
    have t := right.1 ▸ chain_span (mem_upperChain.mpr y.1)
    have no := gaps ord s t
    refine ⟨(upperHull_iff_graph_or_ray p).mpr (.inr ⟨s,no.1,?_⟩),(upperHull_iff_graph_or_ray p).mpr (.inr ⟨t,no.2,?_⟩)⟩
    · rw [left.1];exact left.2.trans_eq (RoofSite.vertex_height x.1)
    · rw [right.1];exact right.2.trans_eq (RoofSite.vertex_height y.1)
  constructor
  · rintro ⟨e,he,on⟩
    change e∈(Option.bind _ _).toList at he
    obtain ⟨a,ha,b,hb,ray⟩ := (by simpa [endReport,Option.bind_eq_some_iff] using he :
      ∃ a,endpoint (UpperChain S) false=some a ∧ ∃ b,endpoint (UpperChain T) true=some b ∧ rayRay a b=some e)
    obtain ⟨l,r⟩ := (rayRay_spec a b p).mp ⟨e,ray,on⟩
    exact back a b ha hb l r
  · rintro ⟨s,t⟩
    have sa := side_span s;have tb := side_span t
    obtain ⟨a,ha⟩ : ∃ a,endpoint (UpperChain S) false=some a := by
      obtain ⟨v,hv,_⟩ := sa.1.1
      exact ⟨_,List.getLast?_eq_some_getLast (List.ne_nil_of_mem hv)⟩
    obtain ⟨b,hb⟩ : ∃ b,endpoint (UpperChain T) true=some b := by
      obtain ⟨v,hv,_⟩ := tb.1.1
      exact ⟨_,List.head?_eq_some_head (List.ne_nil_of_mem hv)⟩
    have av := (endpoint_spec _ _).mp ha
    have bv := (endpoint_spec _ _).mp hb
    have bound := ord a.1 b.1 (chain_span (mem_upperChain.mpr av.1)) (chain_span (mem_upperChain.mpr bv.1))
    obtain ⟨q,hq,pq⟩ := sa.1.2
    obtain ⟨w,hw,wp⟩ := tb.1.1
    have leftBound : p.1≤a.1 := pq.trans (av.2 _ (upperVertices_subset _ (mem_upperChain.mp hq)))
    have rightBound : b.1≤p.1 := (bv.2 _ (upperVertices_subset _ (mem_upperChain.mp hw))).trans wp
    have leq : p.1=a.1 := leftBound.antisymm (bound.trans rightBound)
    have req : p.1=b.1 := (leftBound.trans bound).antisymm rightBound
    obtain ⟨e,rec,on⟩ := (rayRay_spec a b p).mpr ⟨⟨leq,by rw [RoofSite.vertex_height av.1,←leq];exact sa.2⟩,
      ⟨req,by rw [RoofSite.vertex_height bv.1,←req];exact tb.2⟩⟩
    exact ⟨e,by simp [endReport,ha,hb,rec],on⟩

theorem Before.static {I : Inputs} (ord : Before I.left.toFinset I.right.toFinset) {visible : List Point}
    (out : visible=I.visible) :
    (StaticState.mk visible (endReport (endpoint (UpperChain I.left.toFinset) false)
      (endpoint (UpperChain I.right.toFinset) true)) [] []).Correct I := by
  obtain ⟨a,b⟩ := ord.maximal ∅ ∅
  exact ⟨out,ord.report,⟨[],by simpa using a,rfl⟩,⟨[],by simpa using b,rfl⟩⟩

theorem Before.replace {I : Inputs} {d p L} (old : Before I.left.toFinset I.right.toFinset)
    (edit : LegalReplace I d p L) : Before (I.replace d p L).left.toFinset (I.replace d p L).right.toFinset := by
  cases d with
  | false => exact old.shrink edit.shrinking Subset.rfl
  | true => exact old.shrink Subset.rfl edit.shrinking

end DCH.Merger.Reestablish
