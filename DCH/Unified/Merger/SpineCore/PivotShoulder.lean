module
public import DCH.Unified.Merger.SpineCore.PivotCrossing
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.SpineCore.Seek
open DCH.Merger DisjointCoreWindow Overlay Historical Set Init
open Cross (Stu Model Joint)
open PerturbCmp
open scoped Classical

variable {τ : Params} {A : Inputs} {x : DisjointCore.Data} {b : Bool}
  {k : Shortcut} {a u p z : Point}

local notation "S" => Stu A (!b)
local notation "V" => Stu A b
local notation "H" => x.family τ b
local notation "sroof" => roof (UpperChain S)
local notation "vroof" => roof (UpperChain V)

theorem cutPoint_below (h : Hidden V H k a u p z) (F : CutFaces V H k a u p)
    (P : PairAt τ A x b) (safe : DisjointCore.StrictLocal k S V)
    (vertex : ∀ q ∈ V, q ∈ upperVertices V)
    (pos : F.left.1 ∈ Icc P.e.point.1 P.f.point.1) : sroof F.left.1 < vroof F.left.1 := by
  have surface : F.left.2 = vroof F.left.1 :=
    F.onEdge.trans (edge_roof h.edge ⟨F.low,F.high.le⟩).symm
  let q : Point := (F.left.1,sroof F.left.1)
  have mq : q ∈ upperClosure S := closure_iff_roof.mpr ⟨Rim.span (P.strip.domains _ pos).1,le_rfl⟩
  have extent : F.left.1 ∈ k.extent (upperClosure V) := by
    change (F.left.1,k.height F.left.1) ∈ upperClosure V
    rw [←F.leftHeight,Prod.mk.eta]
    exact (mem_clippedRegion.mp F.leftMem).1
  have impossible (mv : q ∈ V) (same : sroof F.left.1 = vroof F.left.1) : False := by
    have span_ := P.strip.domains _ pos
    obtain ⟨e,he⟩ := Seeding.gate_edge P.strip.toGeometry
      (Seeding.meeting_gate P.strip.gp P.strip.dis (Rim.span span_.1) (Rim.span span_.2) same)
    obtain ⟨i,hi⟩ := P.strip.toGeometry.cross P.strip.lo P.strip.hi e (P.range e)
    have col : i.point.1 = F.left.1 := (congrArg Prod.fst hi).trans he
    exact i.no_vertex (vertex q mv) col.symm
  rcases safe q mq extent with lt | ⟨eq,mem⟩ | ⟨eq,mem⟩
  · exact lt.trans_eq (F.leftHeight.symm.trans surface)
  all_goals
    have col := congrArg Prod.fst eq
    have ht := congrArg Prod.snd eq
    change F.left.1 = _ at col
    change sroof F.left.1 = _ at ht
    apply (impossible (eq.symm ▸ mem) ?_).elim
    rw [←surface,F.leftHeight,ht,col]
    first
    | solve | simp [Shortcut.height]
    | exact (Edge.on_right (e:=⟨k.left,k.right⟩) (.inl k.ordered)).2

theorem first_before_cut (h : Hidden V H k a u p z) (F : CutFaces V H k a u p)
    (P : PairAt τ A x b) (safe : DisjointCore.StrictLocal k S V)
    (vertex : ∀ q ∈ V, q ∈ upperVertices V)
    (pos : p.1 ∈ Ico P.e.point.1 P.f.point.1) : P.e.point.1 < F.left.1 := by
  have eq := Seeding.common P.strip P.e (P.range P.e)
  rcases lt_trichotomy P.e.point.1 F.left.1 with lt|same|gt
  · exact lt
  · exact ((cutPoint_below h F P safe vertex (same ▸ P.range P.e)).ne (same ▸ eq)).elim
  exact ((h.lower F P ⟨gt,pos.1⟩ (P.range P.e)).ne eq).elim

theorem forward_of_le (P : PairAt τ A x b) {y : ℝ}
    (pos : y ∈ Icc P.e.point.1 P.f.point.1) (le : sroof y ≤ vroof y) :
    y ∈ forwardZone S V H := by
  have dom := P.strip.domains _ pos
  let q : Point := (y,sroof y)
  have ml : q ∈ upperClosure S := closure_iff_roof.mpr ⟨Rim.span dom.1,le_rfl⟩
  have mr : q ∈ upperClosure V := closure_iff_roof.mpr ⟨Rim.span dom.2,le⟩
  have mem := (clipped_classification P.strip.front ml).1.mpr mr
  rw [←discretize_exact] at mem
  exact (closure_iff_roof.mp mem).2

/-- A column at which the opposite roof is at least as high precedes an
opening on the guard edge. Use the last equality before the cutting point. -/
theorem shoulder_opening (h : Hidden V H k a u p z) (F : CutFaces V H k a u p)
    (P : PairAt τ A x b) {y : ℝ} (lo : a.1 ≤ y) (first : P.e.point.1 ≤ y)
    (hi : y < F.left.1) (end_ : F.left.1 ≤ P.f.point.1)
    (bad : vroof y ≤ sroof y) (good : sroof F.left.1 < vroof F.left.1) :
    ∃ w : Joint A (!b), w.i.r = u := by
  let E := {t ∈ Icc y F.left.1 | sroof t = vroof t}
  obtain ⟨q,m,ls,rs⟩ := sign_change (upperChain_increasing S) (upperChain_increasing V)
    hi.le (.inr ⟨bad,good.le⟩)
  have cl : IsClosed E := isClosed_Icc.inter (isClosed_eq (roof_continuous (upperChain_increasing S))
    (roof_continuous (upperChain_increasing V)))
  obtain ⟨mem,largest⟩ := cl.isGreatest_csSup ⟨q.1,m,ls.symm.trans rs⟩ ⟨_,fun _ mt => mt.1.2⟩
  let t := sSup E
  change t ∈ E at mem
  have span_ : t ∈ Icc P.e.point.1 P.f.point.1 := ⟨first.trans mem.1.1,mem.1.2.trans end_⟩
  have dom := P.strip.domains _ span_
  obtain ⟨e,he⟩ := Seeding.gate_edge P.strip.toGeometry
    (Seeding.meeting_gate P.strip.gp P.strip.dis (Rim.span dom.1) (Rim.span dom.2) mem.2)
  obtain ⟨i,eq⟩ := P.strip.toGeometry.cross P.strip.lo P.strip.hi e (P.range e)
  have slope : Axis.Opens (Seeding.uncut e P.strip.front) (Seeding.uncut i P.strip.back) := by
    apply Axis.at_start eq (he.trans_lt (mem.1.2.lt_of_ne fun same => good.ne (same ▸ mem.2)))
    rw [he]
    intro s hs
    by_contra! neg
    obtain ⟨q,m,ls,rs⟩ := sign_change (upperChain_increasing S) (upperChain_increasing V)
      hs.2.le (.inr ⟨neg,good.le⟩)
    have mq : q.1 ∈ E := ⟨⟨mem.1.1.trans (hs.1.le.trans m.1),m.2⟩,ls.symm.trans rs⟩
    exact (hs.1.trans_le m.1).not_ge (largest mq)
  let w' : Cross.Turn S V := ⟨Seeding.uncut e P.strip.front,
    Seeding.uncut i P.strip.back,eq,slope⟩
  have rev : Stu A (!(!b)) = V := congrArg (Stu A) (Bool.not_not b)
  let w : Joint A (!b) := Eq.mpr (congrArg (Cross.Turn S) rev) w'
  have transport (V' : Finset Point) (rev : V' = V) (w' : Cross.Turn S V) :
      (Eq.mpr (congrArg (Cross.Turn S) rev) w').i.r = w'.i.r := by
    subst V'
    rfl
  have wi := transport _ rev w'
  change w.i.r = i.r at wi
  have wr : w.i.r = u := by
    have hc : i.point.1 = t := (congrArg Prod.fst eq).trans he
    exact wi.trans ((Cross.at_column h.edge (e:=i)
      (hc.symm ▸ ⟨lo.trans mem.1.1,mem.1.2.trans F.high.le⟩)).2.symm)
  exact ⟨w,wr⟩

end DCH.Unified.Merger.SpineCore.Seek
