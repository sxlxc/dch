module

public import DCH.Merger.RefinePhase
public import DCH.Merger.RayScan
import Mathlib.Tactic

/-! Establish the ray intersections of a new phase-I/II selection by
scanning from its vertical alignment. The two scans stop on their incident
edge, leaving the remainder available to the child construction sites. -/

@[expose] public section
noncomputable section
namespace DCH.Merger
open Set Overlay

variable {S T U : Finset Point} {H : Finset Shortcut}
local notation "C" => PointCertificate S T H
local notation "End" => SiteEnd S T H
local notation "B" => clippedRegion (upperClosure T) H

theorem EdgeEquality.outside_selected (e : EdgeEquality S T H) (c : C) :
    e.point.1 ∉ Ioo c.left.1 c.right.1 := by
  intro h
  have width := h.1.trans h.2
  exact (pointChord_clear c width e.inner (Ioo_subset_Icc_self h)).not_ge (pointChord_below_outer c width e.facing h)

theorem SiteEnd.exits_ordered (p q : End) (order : p.Ordered q) : p.toRight.1 ≤ q.toLeft.1 := by
  cases p with
  | selected c =>
    cases q with
    | selected d => exact order.2.le
    | equality e =>
      exact le_of_not_gt (fun lt => e.outside_selected c ⟨c.origin_mem.1.trans_lt order.1,lt⟩)
  | equality e =>
    cases q with
    | selected c =>
      exact le_of_not_gt (fun lt => e.outside_selected c ⟨lt,order.1.trans_le c.origin_mem.2⟩)
    | equality f => exact order.1.le

def SiteInput.probe (v : SiteInput S) (right : Bool) : Probe :=
  ⟨v.p,if right then v.ray.toLeft else v.ray.toRight,right⟩

def SiteInput.exitPoint (c : C) (right : Bool) : Point := if right then c.right else c.left

theorem SiteInput.probe_exit (v : SiteInput S) (c : C) (eq : c.origin = v.p) (right : Bool) :
    (v.probe right).On (SiteInput.exitPoint c right) ∧ SiteInput.exitPoint c right ∈ frontier B ∧
    ∀ z, (v.probe right).On z → z ∈ frontier B → z = SiteInput.exitPoint c right := by
  obtain ⟨sl,sr⟩ := v.ray.directions_congr c.rays eq.symm
  obtain ⟨_,_,_,_,_,lf,_,rf⟩ := c.rays.exits c.inside
  cases right
  · have atLeft (t : ℝ) : (v.probe false).atTime t = c.rays.leftPoint t := by
      simp only [probe,Bool.false_eq_true,↓reduceIte,Probe.atTime,VertexRays.leftPoint,sl,←eq]
      cases c.rays.toRight <;> rfl
    refine ⟨⟨c.leftTime,c.leftPos.le,atLeft _⟩,c.leftExit,?_⟩
    rintro z ⟨t,ht,rfl⟩ front
    rw [atLeft] at front ⊢
    rw [((lf _ ht).mp front).trans ((lf _ c.leftPos.le).mp c.leftExit).symm]
    rfl
  · have atRight (t : ℝ) : (v.probe true).atTime t = c.rays.rightPoint t := by
      simp only [probe,↓reduceIte,Probe.atTime,VertexRays.rightPoint,sr,←eq]
      cases c.rays.toLeft <;> rfl
    refine ⟨⟨c.rightTime,c.rightPos.le,atRight _⟩,c.rightExit,?_⟩
    rintro z ⟨t,ht,rfl⟩ front
    rw [atRight] at front ⊢
    rw [((rf _ ht).mp front).trans ((rf _ c.rightPos.le).mp c.rightExit).symm]
    rfl

structure Shot where
  point : Option Point
  remaining : List Edge
  tests : ℕ

def shoot (r : Probe) : List Edge → Shot
  | [] => ⟨none,[],0⟩
  | e::es =>
    match hit r (.edge e) with
    | some z => ⟨some z,e::es,1⟩
    | none => let rest := shoot r es; ⟨rest.point,rest.remaining,rest.tests+1⟩

theorem shoot_correct (r : Probe) (E : List Edge) (p : Point) (on : r.On p) (covered : Graph E p)
    (valid : ∀ e ∈ E, e.Valid) (unique : ∀ z, r.On z → Graph E z → z=p) :
    let shot := shoot r E
    shot.point = some p ∧ shot.remaining.IsSuffix E ∧
      (∃ e es, shot.remaining = e::es ∧ e.On p) ∧ shot.tests + shot.remaining.length = E.length+1 := by
  induction E with
  | nil => simp [Graph] at covered
  | cons e es ih =>
    cases test : hit r (.edge e) with
    | some z =>
      obtain ⟨ray,edge⟩ := hit_sound (f := .edge e) (valid e (by simp)) test
      obtain rfl := unique z ray ⟨e,by simp,edge⟩
      exact ⟨by simp [shoot,test],by simp [shoot,test],⟨e,es,by simp [shoot,test],edge⟩,by simp [shoot,test,Nat.add_comm]⟩
    | none =>
      have missing : ¬e.On p := fun h => by
        obtain ⟨z,hz⟩ := hit_complete (f := .edge e) on h
        rw [test] at hz
        contradiction
      obtain ⟨t,ht,hp⟩ := covered
      have sub {z} (h : Graph es z) : Graph (e::es) z := ⟨h.choose,List.mem_cons_of_mem _ h.choose_spec.1,h.choose_spec.2⟩
      obtain ⟨point,suffix,head,cost⟩ := ih ⟨t,(List.mem_cons.mp ht).resolve_left (fun eq => missing (eq ▸ hp)),hp⟩
        (fun t ht => valid _ (List.mem_cons_of_mem _ ht)) (fun z ray g => unique z ray (sub g))
      simp only [shoot,test,List.length_cons]
      exact ⟨point,suffix.trans (List.suffix_cons _ _),head,by omega⟩

/-- Both geometric answers come from scans of the outer chain confined to
the two actual child intervals of this selection. -/
theorem shoot_pivot (W : EdgeWindows S U) {p q : End} (v : SiteInput S) (c : C) (eq : c.origin = v.p)
    (l : p.Ordered (.selected c)) (r : (SiteEnd.selected c).Ordered q)
    (model : RoofSite S T U H p.point.1 q.point.1) :
    let Eₗ := (W p.point.1 v.p.1).2.middle.reverse
    let Eᵣ := (W v.p.1 q.point.1).2.middle
    (shoot (v.probe false) Eₗ).point = some c.left ∧ (shoot (v.probe true) Eᵣ).point = some c.right ∧
    (shoot (v.probe false) Eₗ).tests + (shoot (v.probe false) Eₗ).remaining.length = Eₗ.length+1 ∧
    (shoot (v.probe true) Eᵣ).tests + (shoot (v.probe true) Eᵣ).remaining.length = Eᵣ.length+1 := by
  have pl : p.point.1 ≤ p.toRight.1 := by cases p with | selected d => exact d.origin_mem.2 | equality d => rfl
  have qr : q.toLeft.1 ≤ q.point.1 := by cases q with | selected d => exact d.origin_mem.1 | equality d => rfl
  have left := pl.trans (p.exits_ordered (.selected c) l)
  have right := ((SiteEnd.selected c).exits_ordered q r).trans qr
  have cover {lo hi : ℝ} (w : Window (edges (UpperChain U)) lo hi) (dir : Bool)
      (h : (SiteInput.exitPoint c dir).1 ∈ Icc lo hi) (within : Icc lo hi ⊆ Icc p.point.1 q.point.1) :
      (v.probe dir).On (SiteInput.exitPoint c dir) ∧ Graph w.middle (SiteInput.exitPoint c dir) ∧
      ∀ z, (v.probe dir).On z → Graph w.middle z → z = SiteInput.exitPoint c dir := by
    obtain ⟨on,front,unique⟩ := v.probe_exit c eq dir
    refine ⟨on,(w.graph h).mpr ((graph_roof (upperChain_increasing U) _).mpr
      ⟨model.span (within h),model.frontier_height front (within h)⟩),?_⟩
    intro z ray geom
    apply unique _ ray
    rw [←model.clipped]
    apply (upperHull_iff_graph_or_ray z).mpr (.inl ?_)
    obtain ⟨e,he,edge⟩ := geom
    exact ⟨e,by rw [w.split]; simp [he],edge⟩
  let wl := (W p.point.1 v.p.1).2
  let wr := (W v.p.1 q.point.1).2
  have h₁ := cover wl false ⟨left,eq ▸ c.origin_mem.1⟩ (Icc_subset_Icc le_rfl (eq ▸ r.1.le))
  have h₂ := cover wr true ⟨eq ▸ c.origin_mem.2,right⟩ (Icc_subset_Icc (eq ▸ l.1.le) le_rfl)
  have sorted := upperChain_increasing U
  have valid := (wl.valid_ordered sorted).1
  have reverse {z} : Graph wl.middle.reverse z ↔ Graph wl.middle z := by simp [Graph]
  have ansL := shoot_correct _ wl.middle.reverse _ h₁.1 (reverse.mpr h₁.2.1) (by simpa using valid)
    (fun z ray g => h₁.2.2 z ray (reverse.mp g))
  have ansR := shoot_correct _ wr.middle _ h₂.1 h₂.2.1 (wr.valid_ordered sorted).1 h₂.2.2
  exact ⟨ansL.1,ansR.1,ansL.2.2.2,ansR.2.2.2⟩

end DCH.Merger
