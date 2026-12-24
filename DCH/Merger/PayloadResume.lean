module

public import DCH.Merger.PayloadInitial
import Mathlib.Tactic

/-! Resume the old search after either selected end retracts or becomes
inverted. The erased cutoff history is proved from actual current and
previous numerical tests on the same stable vertex payloads. -/

@[expose] public section
noncomputable section
namespace DCH.Merger
open Set OracleArray Overlay
open scoped Classical
variable {S T U V : Finset Point} {H K : Finset Shortcut}
local notation "IEnd" => InitialEnd S T U H
local notation "C" => PointCertificate S T H

theorem stored_shrinks (p q : PointCertificate S V K) (a : Former p T U H) (b : Former q T U H)
    (s : PayloadState S) (previous : s.rows.Realizes (fun v => v.test (some p.right) (some q.left)) s.old)
    {c : ProtectedColoring s.rows.size} (current : s.rows.Realizes (fun v => v.test a.red b.blue) c)
    (shrink : clippedRegion (upperClosure T) H ⊆ clippedRegion (upperClosure V) K) : s.old.Shrinks c := by
  have bits (i : ℕ) (hi : i<s.rows.size) :
      (i+1≤c.redEnd.val → i+1≤s.old.redEnd.val) ∧
      (c.beforeBlue.val < i+1 → s.old.beforeBlue.val < i+1) := by
    let v := s.rows.get i hi
    obtain ⟨l₁,r₁⟩ := Prod.mk.inj ((v.test_eq a.red b.blue).symm.trans (current i hi))
    obtain ⟨l₂,r₂⟩ := Prod.mk.inj ((v.test_eq (some p.right) (some q.left)).symm.trans (previous i hi))
    simp only [decide_eq_decide] at l₁ r₁ l₂ r₂
    exact ⟨fun h => l₂.mp ⟨_,rfl,a.red_shrinks _ shrink (l₁.mpr h)⟩,
      fun h => r₂.mp ⟨_,rfl,b.blue_shrinks _ shrink (r₁.mpr h)⟩⟩
  have rn := c.redEnd.isLt
  have bo := s.old.beforeBlue.isLt
  constructor
  · by_contra! bad
    have h := (bits s.old.redEnd.val (by omega)).1 (by omega)
    omega
  · by_contra! bad
    have h := (bits c.beforeBlue.val (by omega)).2 (by omega)
    omega

private theorem no_free {s : Slice (SiteInput S)} {red blue : Option Point} {c : ProtectedColoring s.size}
    (bits : s.Realizes (fun v => v.test red blue) c) (i : ℕ) (hi : i<s.size) :
    c.Uncolored (i+1) ↔ ¬siteRed red (s.get i hi) ∧ ¬siteBlue blue (s.get i hi) := by
  obtain ⟨a,b⟩ := Prod.mk.inj (((s.get i hi).test_eq red blue).symm.trans (bits i hi))
  simp only [decide_eq_decide] at a b
  unfold ProtectedColoring.Uncolored
  grind

structure StoredOpening {p q : PointCertificate S V K} (a : Former p T U H) (b : Former q T U H) (s : PayloadState S) where
  colors : ProtectedColoring s.rows.size
  bits : s.rows.Realizes (fun v => v.test a.red b.blue) colors
  history : s.old.Shrinks colors
  i : ℕ
  bound : i<s.rows.size
  free : colors.Uncolored (i+1)
  observed : (s.rows.query s.state history (fun v => v.test a.red b.blue) bits).1 = .cut (i+1) free

theorem stored_opening (p q : PointCertificate S V K) (a : Former p T U H) (b : Former q T U H) (s : PayloadState S)
    (rows : SliceRows p.origin q.origin s.rows) (separated : p.right.1 < q.left.1)
    (prev : s.rows.Realizes (fun v => v.test (some p.right) (some q.left)) s.old)
    (inv : a.red=none ∨ b.blue=none) (shrink : clippedRegion (upperClosure T) H ⊆ clippedRegion (upperClosure V) K) :
    Nonempty (StoredOpening a b s) := by
  obtain ⟨c,bits⟩ := rows.colorsFor a.red b.blue
  have history := stored_shrinks p q a b s prev bits shrink
  have ord := p.origin_mem.2.trans (separated.le.trans q.origin_mem.1)
  have locate (z : Point) (vert : z∈upperVertices S) (range : z.1∈Icc p.origin.1 q.origin.1) :
      ∃ (i : ℕ) (hi : i<s.rows.size), (s.rows.get i hi).p=z := by
    obtain ⟨w,hw,eq⟩ := rows.complete _ vert range
    obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hw
    have pos : i<s.rows.size := by simpa using hi
    exact ⟨i,pos,by rwa [←s.rows.atIndex i pos]⟩
  have available : ∃ i, c.Uncolored i := by
    rcases inv with left|right
    · obtain ⟨i,hi,eq⟩ := locate p.origin p.rays.vertex ⟨le_rfl,ord⟩
      let v := s.rows.get i hi
      have dir := (v.ray.directions_congr p.rays eq).2
      refine ⟨i+1,(no_free bits i hi).mpr ⟨by simp [left,siteRed],?_⟩⟩
      intro h
      have test := b.blue_shrinks v shrink h
      have old : leftShadowTest p.rays q.left := by simpa only [leftShadowTest,dir,show v.p=p.origin from eq] using test
      exact separated.not_ge ((leftTest_iff p q).mp old)
    · obtain ⟨i,hi,eq⟩ := locate q.origin q.rays.vertex ⟨ord,le_rfl⟩
      let v := s.rows.get i hi
      have dir := (v.ray.directions_congr q.rays eq).1
      refine ⟨i+1,(no_free bits i hi).mpr ⟨?_,by simp [right,siteBlue]⟩⟩
      intro h
      have test := a.red_shrinks v shrink h
      have old : rightShadowTest q.rays p.right := by simpa only [rightShadowTest,dir,show v.p=q.origin from eq] using test
      exact separated.not_ge ((rightTest_iff p q).mp old)
  cases obs : (s.rows.query s.state history (fun v => v.test a.red b.blue) bits).1 with
  | pause t covered => obtain ⟨i,free⟩ := available; exact (covered i free).elim
  | cut i free =>
    have real := free.real
    cases i with
    | zero => omega
    | succ i => exact ⟨⟨c,bits,history,i,real.2,free,obs⟩⟩

inductive ResumeRun (W : EdgeWindows S U) {p q : PointCertificate S V K} (s : PayloadState S) :
    Former p T U H → Former q T U H → List (SiteBand S T H) → Prop
  | retained (c d : C) (ep : p.origin=c.origin) (eq : q.origin=d.origin)
      (run : PayloadRun W (.selected c) (.selected d) s bands work) :
      ResumeRun W s (.retains c ep) (.retains d eq) ((bands.map StoredBand.band).map .ordinary)
  | reopened {a b} (inv : a.red=none ∨ b.blue=none) (o : StoredOpening a b s) (t : IEnd)
      (cl : Classification (s.rows.get o.i o.bound) t)
      (left : PayloadInitial W a.endpoint t (s.rows.left (o.i+1) o.bound) F)
      (right : PayloadInitial W t b.endpoint (s.rows.right (o.i+1) o.bound) G) : ResumeRun W s a b (F++G)

theorem resume_site (W : EdgeWindows S U) (p q : PointCertificate S V K) (a : Former p T U H) (b : Former q T U H)
    (s : PayloadState S) (rows : SliceRows p.origin q.origin s.rows) (separated : p.right.1<q.left.1)
    (prev : s.rows.Realizes (fun v => v.test (some p.right) (some q.left)) s.old)
    (shrink : clippedRegion (upperClosure T) H ⊆ clippedRegion (upperClosure V) K)
    (model : RoofSite S T U H p.origin.1 q.origin.1) :
    ∃ F, ResumeRun W s a b F ∧ SiteBand.Tiling U p.origin.1 q.origin.1 F := by
  have ord := p.origin_mem.2.trans_lt (separated.trans_le q.origin_mem.1)
  by_cases inv : a.red=none ∨ b.blue=none
  · obtain ⟨o⟩ := stored_opening p q a b s rows separated prev inv shrink
    let v := s.rows.get o.i o.bound
    have hm : v∈s.rows.items := by rw [show v=s.rows.get o.i o.bound from rfl,←s.rows.atIndex o.i o.bound]; apply List.getElem_mem
    have range := rows.contained v hm
    obtain ⟨t,cl,eq⟩ := classifyPivot model v range
    have free := (no_free o.bits o.i o.bound).mp o.free
    obtain ⟨l,r⟩ := rows.split o.bound
    have lm : RoofSite S T U H a.endpoint.point.1 t.point.1 := by rw [a.point_eq,eq]; exact model.restrict le_rfl range.2
    have rm : RoofSite S T U H t.point.1 b.endpoint.point.1 := by rw [b.point_eq,eq]; exact model.restrict range.1 le_rfl
    obtain ⟨F,lrun⟩ := repairPayloadInitial W a.endpoint t _ (by rwa [a.point_eq,eq]) (by simpa only [a.point_eq,eq] using range.1)
      (left_compatible a v cl range.1 free.1) lm
    obtain ⟨G,rrun⟩ := repairPayloadInitial W t b.endpoint _ (by rwa [b.point_eq,eq]) (by simpa only [b.point_eq,eq] using range.2)
      (right_compatible b v cl range.2 free.2) rm
    exact ⟨_,.reopened inv o t cl lrun rrun,by simpa only [a.point_eq,b.point_eq] using (lrun.certificate lm).append (rrun.certificate rm)⟩
  · cases a with
    | inverted => simp [Former.red] at inv
    | retains c ep =>
      cases b with
      | inverted => simp [Former.blue] at inv
      | retains d eq =>
        have sep := still_separate p q c d ep eq separated shrink
        have geom : SliceRows (SiteEnd.selected c).point (SiteEnd.selected d).point s.rows := by simpa [SiteEnd.point,←ep,←eq] using rows
        obtain ⟨col,bits⟩ := geom.colors (p:=.selected c) (q:=.selected d)
        have history := stored_shrinks p q (.retains c ep) (.retains d eq) s prev bits (U:=U) shrink
        have localModel : RoofSite S T U H c.origin.1 d.origin.1 := by rwa [←ep,←eq]
        have ordered : (SiteEnd.selected c).Ordered (.selected d) := ⟨by simpa only [SiteEnd.point,←ep,←eq] using ord,sep⟩
        obtain ⟨F,m,run⟩ := refinePayload W (.selected c) (.selected d) s geom (.inr ordered) localModel ⟨col,bits,history⟩
        exact ⟨_,.retained c d ep eq run,by simpa only [SiteEnd.point,←ep,←eq] using run.tiling localModel⟩

end DCH.Merger
