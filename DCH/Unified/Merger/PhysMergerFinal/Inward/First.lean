module
public import DCH.Unified.Merger.PhysMergerFinal.Inward.Fence
import Mathlib.Tactic

/-! Select the first contact by continuity in the scan direction. General
position and local cuts turn it into an actual clipped edge equality. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Start.Inward
open PointerMachine HeapFrame DCH.Merger DisjointCore DisjointCoreFront DisjointCoreTwoPhase
open ColumnRay SymbolicApply FingerTree24Mut PerturbCmp Overlay
open TieBookWrapper (Heap)
open TwoPhaseEngine TwoPhaseEngine.Contact
open DCH.Unified.JoinDelete (ifEq ifEq_true ifEq_false)
open scoped Classical

variable {s t u : State} {f : Heap} {q p r : Exact.Query}
  {east pick more : Bool} {τ : Params}

open Set
variable {S T : Finset Point} {xs ys : List Loc} {x y z : ℝ} {g : Gate}
  {loc out : Point → Loc} {a b c d : Point}
variable {H : Finset Shortcut}

def Throughout (east : Bool) (S T : Finset Point) (x y : ℝ) :=
  ∀ r ∈ Icc (axis east x) (axis east y), roofAt east T r < roofAt east S r

private theorem first_zero {A B : ℝ → ℝ} (ca : Continuous A) (cb : Continuous B)
    (start : B x < A x) (fail : ¬ ∀ r ∈ Icc x y, B r < A r) :
    ∃ z ∈ Ioc x y, A z = B z ∧ ∀ r ∈ Ioo x z, B r < A r := by
  let W := Icc x y ∩ {r | A r ≤ B r}
  have closed : IsClosed W := isClosed_Icc.inter (isClosed_le ca cb)
  have ne : W.Nonempty := by
    push Not at fail
    obtain ⟨z,m,h⟩ := fail
    exact ⟨z,m,h⟩
  have low : BddBelow W := ⟨x,fun _ h => h.1.1⟩
  obtain ⟨⟨⟨l,r⟩,ok⟩,least⟩ := closed.isLeast_csInf ne low
  let z := sInf W
  have le : A z ≤ B z := ok
  have xz : x < z := lt_of_le_of_ne l (fun e => start.not_ge (e.symm ▸ le))
  obtain ⟨w,loc,eq⟩ := intermediate_value_Icc' xz.le (ca.sub cb).continuousOn
    (show (0 : ℝ) ∈ Icc (A z - B z) (A x - B x) from
      ⟨sub_nonpos.mpr le,(sub_pos.mpr start).le⟩)
  have zero : A w = B w := sub_eq_zero.mp eq
  have zw : z = w := le_antisymm
    (least (show w ∈ W from ⟨⟨loc.1,loc.2.trans r⟩,zero.le⟩)) loc.2
  refine ⟨z,⟨xz,r⟩,by rw [zw,zero],?_⟩
  intro v m
  exact lt_of_not_ge fun bad =>
    m.2.not_ge (least (show v ∈ W from ⟨⟨m.1.le,m.2.le.trans r⟩,bad⟩))

private theorem roof_cont (east : Bool) (S : Finset Point) : Continuous (roofAt east S) := by
  have ax : Continuous (axis east) := by
    cases east
    · exact continuous_id.neg
    exact continuous_id
  exact (roof_continuous (upperChain_increasing S)).comp ax

theorem span_at (start : Starts east S x a b) (span : InnerSpan (UpperChain S) y)
    (lt : axis east x < axis east z) (le : axis east z ≤ axis east y) :
    InnerSpan (UpperChain S) z := by
  obtain ⟨⟨p,mp,l⟩,q,mq,r⟩ := span
  have before := start.2.1.trans_lt lt
  have ma := mem_upperChain.mpr start.1.points.1
  cases east <;> simp only [axis,Bool.false_eq_true,ite_false,ite_true,neg_lt_neg_iff,
    neg_le_neg_iff] at before le
  · exact ⟨⟨p,mp,l.trans_le le⟩,a,ma,before⟩
  exact ⟨⟨a,ma,before⟩,q,mq,le.trans_lt r⟩

theorem equality_at (opp : Opposite S T T)
    (cuts : ∀ k ∈ H, k.Local (upperClosure S) (upperClosure T))
    (first : InnerSpan (UpperChain S) z) (second : InnerSpan (UpperChain T) z)
    (same : roof (UpperChain S) z = roof (UpperChain T) z) :
    ∃ e : EdgeEquality S T H, e.point.1 = z ∧ e.point.2 = roof (UpperChain T) e.point.1 := by
  have clip : upperClosure T = clippedRegion (upperClosure T) ∅ := by simp [clippedRegion]
  have site : RoofSite S T T ∅ z z := by
    refine ⟨clip,?_,?_,?_⟩
    · simpa using second
    · obtain ⟨⟨l,ml,lo⟩,r,mr,hi⟩ := first
      simpa using (show Spans (UpperChain S) z from ⟨⟨l,ml,lo.le⟩,r,mr,hi.le⟩)
    intro p mp _
    rw [←clip]
    have inside := upperVertices_subset _ mp
    exact no_partner_boundary opp.1 inside (Finset.disjoint_left.mp opp.2.1 inside)
  obtain ⟨e,eq⟩ := site.equality_record (z:=(z,roof (UpperChain S) z))
    ⟨⟨le_rfl,le_rfl⟩,rfl,same⟩
  have front := e.facing
  rw [←clip] at front
  let d : EdgeEquality S T H :=
    ⟨e.point,e.l,e.r,e.edge,e.along,e.column,(front_unchanged cuts e.inner).mpr front⟩
  exact ⟨d,congrArg Prod.fst eq,by change e.point.2 = roof (UpperChain T) e.point.1;rw [eq];exact same⟩

theorem first_contact (m : Lanes f east τ xs ys S T loc out)
    (cuts : ∀ k ∈ H, k.Local (upperClosure S) (upperClosure T))
    (left : Starts east S x a b) (right : Starts east T x c d)
    (span : InnerSpan (UpperChain S) y) (span' : InnerSpan (UpperChain T) y)
    (inv : roof (UpperChain T) x < roof (UpperChain S) x)
    (miss : ¬ Throughout east S T x y) :
    ∃ e : EdgeEquality S T H, axis east e.point.1 ∈ Ioc (axis east x) (axis east y) ∧
      e.point.2 = roof (UpperChain T) e.point.1 ∧ Before east S T x e.point.1 := by
  have start : roofAt east T (axis east x) < roofAt east S (axis east x) := by
    rwa [reflected_roof,reflected_roof]
  obtain ⟨u,range,eq,above⟩ := first_zero (roof_cont east S) (roof_cont east T) start miss
  let z := axis east u
  have flip : axis east z = u := reflected ..
  have hit : axis east z ∈ Ioc (axis east x) (axis east y) := flip.symm ▸ range
  obtain ⟨e,ez,on⟩ := equality_at m.opp cuts (span_at left span hit.1 hit.2)
    (span_at right span' hit.1 hit.2) eq
  exact ⟨e,ez.symm ▸ hit,on,by unfold Before;rw [ez,flip];exact above⟩

end DCH.Unified.Merger.PhysMergerFinal.Start.Inward
