module

public import DCH.Merger.SiteEqualities
import Mathlib.Tactic

/-! The output of the initial phase-I dispatcher, including its suspended
splitters, retains the actual first/last contact when the run begins in
reverse polarity. Adjacent reversed pieces may meet at a temporary cut. -/

@[expose] public section
noncomputable section
namespace DCH.Merger
open Set Overlay TreeSplitter

variable {S T U V : Finset Point} {H K : Finset Shortcut}

namespace ReverseEnd

def handles : ReverseEnd S T H → List (EdgeEquality S T H) | .equality e => [e] | .cut _ => []

def Checked (U : Finset Point) : ReverseEnd S T H → Prop
  | .equality _ => True
  | .cut x => roof (UpperChain U) x < roof (UpperChain S) x

end ReverseEnd

namespace SiteBand

def lo : SiteBand S T H → ℝ | .ordinary b => b.lo | .reversed a _ => a.column

def hi : SiteBand S T H → ℝ | .ordinary b => b.hi | .reversed _ b => b.column

def handles : SiteBand S T H → List (EdgeEquality S T H)
  | .ordinary b => b.endpoints | .reversed a b => a.handles++b.handles

def Sound (U : Finset Point) : SiteBand S T H → Prop
  | .ordinary b => b.Sound U
  | .reversed a b => a.Checked U ∧ b.Checked U ∧
      ∀ x ∈ Ioo a.column b.column, roof (UpperChain U) x < roof (UpperChain S) x

inductive Tiling (U : Finset Point) : ℝ → ℝ → List (SiteBand S T H) → Prop
  | nil (l : ℝ) : Tiling U l l []
  | cons (b : SiteBand S T H) {r F} (sound : b.Sound U) (width : b.lo < b.hi) (rest : Tiling U b.hi r F) :
      Tiling U b.lo r (b::F)

theorem Tiling.append {l m r : ℝ} {F G : List (SiteBand S T H)} (first : Tiling U l m F) (second : Tiling U m r G) :
    Tiling U l r (F++G) := by
  induction first with
  | nil => exact second
  | cons b sound width _ ih => exact .cons b sound width (ih second)

theorem Tiling.fromPhase {l r : ℝ} {bs : List (Band S T H)} (tiling : Band.Tiles l r bs) (ok : ∀ b ∈ bs, b.Sound U) :
    Tiling U l r (bs.map .ordinary) := by
  induction bs generalizing l with
  | nil => exact (show l=r from tiling) ▸ .nil l
  | cons b bs ih =>
    obtain ⟨eq,ord,tail⟩ := tiling
    exact eq ▸ .cons (.ordinary b) (ok _ (by simp)) ord (ih tail (fun a mem => ok _ (List.mem_cons_of_mem _ mem)))

theorem Tiling.span {l r : ℝ} {F : List (SiteBand S T H)} (tiling : Tiling U l r F) : l ≤ r := by
  induction tiling with
  | nil => rfl
  | cons _ _ ord _ ih => exact ord.le.trans ih

theorem Tiling.locate {l r : ℝ} {F : List (SiteBand S T H)} (tiling : Tiling U l r F) (width : l < r)
    {x : ℝ} (col : x ∈ Icc l r) :
    ∃ b ∈ F, b.Sound U ∧ l ≤ b.lo ∧ b.hi ≤ r ∧ x ∈ Icc b.lo b.hi := by
  induction tiling with
  | nil => exact (width.ne rfl).elim
  | @cons b r F sound ord rest ih =>
    by_cases le : x ≤ b.hi
    · exact ⟨b,by simp,sound,le_rfl,rest.span,col.1,le⟩
    · have lt := lt_of_not_ge le
      obtain ⟨c,hc,sound,l,h,range⟩ := ih (lt.trans_le col.2) ⟨lt.le,col.2⟩
      exact ⟨c,List.mem_cons_of_mem _ hc,sound,ord.le.trans l,h,range⟩

theorem Tiling.exact_equalities {l r : ℝ} {F : List (SiteBand S T H)} (tiling : Tiling U l r F)
    (model : RoofSite S T U H l r) (width : l < r)
    (cuts : ∀ h ∈ H, h.Local (upperClosure S) (upperClosure T))
    (gp : GeneralPosition (S ∪ T : Finset Point)) (dis : Disjoint S T)
    (spans : ∀ x ∈ Icc l r, InnerSpan (UpperChain S) x ∧ InnerSpan (UpperChain T) x)
    {z : Point} (col : z.1 ∈ Icc l r) :
    (∃ e ∈ F.flatMap handles, e.point=z) ↔ z ∈ upperHull S ∧ z ∈ upperHull T := by
  constructor
  · rintro ⟨e,_,rfl⟩; exact ⟨e.front,(front_unchanged cuts e.inner).mp e.facing⟩
  rintro ⟨frontS,frontT⟩
  obtain ⟨b,hb,sound,left,right,position⟩ := tiling.locate width col
  apply (show (∃ e ∈ b.handles, e.point=z) → _ from
    fun ⟨e,h,eq⟩ => ⟨e,List.mem_flatMap.mpr ⟨b,hb,h⟩,eq⟩)
  cases b with
  | ordinary b => exact b.reports sound model ⟨left,right⟩ cuts gp dis spans position frontS frontT
  | reversed a b =>
    have memS := (isClosed_upperClosure S).closure_eq ▸ frontS.1
    have hS : z.2 = roof (UpperChain S) z.1 := (closure_iff_roof.mp memS).2.antisymm
      (le_of_not_gt (fun lt => frontS.2 (interior_iff_roof.mpr ⟨(spans _ col).1,lt⟩)))
    have hT := model.frontier_height ((front_unchanged cuts memS).mpr frontT) col
    have eq := hT.symm.trans hS
    have endpoint (a : ReverseEnd S T H) (checked : a.Checked U) (col : a.column=z.1) :
        ∃ e ∈ a.handles, e.point=z := by
      cases a with
      | equality e => exact ⟨e,by simp [ReverseEnd.handles],Prod.ext col
          (e.height.trans ((congrArg (roof (UpperChain S)) col).trans hS.symm))⟩
      | cut x =>
        change x=z.1 at col
        change roof (UpperChain U) x < roof (UpperChain S) x at checked
        exact ((col ▸ checked).ne eq).elim
    rcases position.1.eq_or_lt with same|lt
    · obtain ⟨e,h,eq⟩ := endpoint a sound.1 same
      exact ⟨e,List.mem_append_left _ h,eq⟩
    rcases position.2.eq_or_lt with same|gt
    · obtain ⟨e,h,eq⟩ := endpoint b sound.2.1 same.symm
      exact ⟨e,List.mem_append_right _ h,eq⟩
    exact ((sound.2.2 _ ⟨lt,gt⟩).ne eq).elim

end SiteBand

theorem InitialRun.certificate {W : EdgeWindows S U} {read : ℝ → SiteInput S} {p q : InitialEnd S T U H} {s F}
    (run : InitialRun W read p q s F) (model : RoofSite S T U H p.point.1 q.point.1) :
    SiteBand.Tiling U p.point.1 q.point.1 F := by
  induction run with
  | collapsed eq => exact eq ▸ .nil _
  | repair run =>
    obtain ⟨tiles,sound⟩ := run.certificate model
    exact .fromPhase tiles sound
  | allLeft _ _ ord _ strict =>
    exact .cons (.reversed (.cut _) (.cut _)) ⟨strict _ ⟨le_rfl,ord.le⟩,strict _ ⟨ord.le,le_rfl⟩,fun _ h => strict _ (Ioo_subset_Icc_self h)⟩ ord (.nil _)
  | allRight _ _ ord _ strict =>
    exact .cons (.reversed (.cut _) (.cut _)) ⟨strict _ ⟨le_rfl,ord.le⟩,strict _ ⟨ord.le,le_rfl⟩,fun _ h => strict _ (Ioo_subset_Icc_self h)⟩ ord (.nil _)
  | «prefix» _ _ e _ range strict _ ih =>
    exact .cons (.reversed (.cut _) (.equality e)) ⟨strict _ ⟨le_rfl,range.1⟩,trivial,fun _ h => strict _ ⟨h.1.le,h.2⟩⟩ range.1 (ih (model.restrict range.1.le le_rfl))
  | «suffix» _ _ e _ range strict _ ih =>
    exact (ih (model.restrict le_rfl range.2.le)).append (.cons (.reversed (.equality e) (.cut _))
      ⟨trivial,strict _ ⟨range.2,le_rfl⟩,fun _ h => strict _ ⟨h.1,h.2.le⟩⟩ range.2 (.nil _))

theorem SelectedRun.certificate {read : ℝ → SiteInput S} {W : EdgeWindows S U} {p q : PointCertificate S V K}
    {xs : List ℝ} {s : Closed ℝ xs} {rows : SiteRows read p.origin q.origin xs} {a : Former p T U H} {b : Former q T U H} {F : List (SiteBand S T H)}
    (run : SelectedRun W s rows a b F) (model : RoofSite S T U H p.origin.1 q.origin.1) :
    SiteBand.Tiling U p.origin.1 q.origin.1 F := by
  cases run with
  | retained c d he hf run =>
    have localModel : RoofSite S T U H c.origin.1 d.origin.1 := by rwa [←he,←hf]
    obtain ⟨tiles,sound⟩ := run.certificate localModel
    rw [he,hf]
    exact .fromPhase tiles sound
  | reopened _ cut t cl r₁ r₂ =>
    have keys := cut.range
    have eq : t.point=(read cut.x).p := by cases cl <;> first | rfl | assumption
    have place : t.point.1 = cut.x := (congrArg Prod.fst eq).trans cut.key
    have left : RoofSite S T U H a.endpoint.point.1 t.point.1 := by
      rw [a.point_eq,place]; exact model.restrict le_rfl keys.2
    have right : RoofSite S T U H t.point.1 b.endpoint.point.1 := by
      rw [b.point_eq,place]; exact model.restrict keys.1 le_rfl
    simpa only [a.point_eq,b.point_eq] using (r₁.certificate left).append (r₂.certificate right)

end DCH.Merger
