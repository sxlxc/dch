module

public import DCH.Merger.PivotSelection
import Mathlib.Tactic

/-! Accounting for all inspected splitter brackets, discarded payloads,
saved continuation credit, ray/equality traversals and vertical searches. -/

@[expose] public section
noncomputable section
namespace DCH.Merger
open Set Overlay
open scoped Classical
variable {S T U : Finset Point} {H : Finset Shortcut}
local notation "End" => SiteEnd S T H
local notation "W" => sharpWindows S U
local notation "Event" => PhaseEvent S T H

/-- The event list together with the physical splitter pivot which produced
each event and the exact slices passed to the children. -/
inductive RecordedEvents (w : EdgeWindows S U) : (p q : End) → PayloadState S → List Event → Type
  | stop (p q : End) (s : PayloadState S) : RecordedEvents w p q s []
  | selected {f : PayloadQuery s p q} (a : PayloadPivot f) (c : PointCertificate S T H) (same : c.origin=a.row.p)
      (l : p.Ordered (.selected c)) (r : (SiteEnd.selected c).Ordered q)
      (left : RecordedEvents w p (.selected c) (.fresh a.left) F) (right : RecordedEvents w (.selected c) q (.fresh a.right) G) :
      RecordedEvents w p q s (F ++ .selected p.point.1 q.point.1 a.row c :: G)
  | inverted {f : PayloadQuery s p q} (a : PayloadPivot f) (e g : EdgeEquality S T H)
      (hit : Discovered w p.point.1 a.row.p.1 q.point.1 e g)
      (left : RecordedEvents w p (.equality e) (.fresh (trimSlice .high e.point.1 a.left).1) F)
      (right : RecordedEvents w (.equality g) q (.fresh (trimSlice .low g.point.1 a.right).1) G) :
      RecordedEvents w p q s (F ++ .inverted p.point.1 q.point.1 a.row e g :: G)


/-- Match the actual query tree, including both popped slices at an
inversion, to its saved bands and the splitter work. The two stop cases
distinguish a collapsed interval from a stored continuation. -/
def RecordedEvents.Output {w : EdgeWindows S U} {p q : End} {s es} (log : RecordedEvents w p q s es)
    (bands : List (StoredBand S T H)) (work : ℕ) : Prop :=
  match log with
  | .stop p q s =>
    (p.point.1=q.point.1 ∧ bands=[] ∧ work=0) ∨
    ∃ (f : PayloadQuery s p q) (a : PayloadPause f),p.Ordered q ∧ SliceRows p.point q.point s.rows ∧
      bands=[.normal p q a.saved] ∧ work=f.answer.2
  | @selected _ _ _ _ _ _ _ _ _ _ f _ _ _ _ _ l r =>
    ∃ F G m n,l.Output F m ∧ r.Output G n ∧ bands=F++G ∧ work=m+n+f.answer.2
  | @inverted _ _ _ _ _ _ _ _ _ _ f a e g _ l r =>
    ∃ F G m n,l.Output F m ∧ r.Output G n ∧ bands=F++.inverted e g::G ∧
      work=m+n+f.answer.2+(trimSlice .high e.point.1 a.left).2+(trimSlice .low g.point.1 a.right).2

structure RecordedEvents.Production {w : EdgeWindows S U} {p q : End} {s es}
    (log : RecordedEvents w p q s es) (bands : List (StoredBand S T H)) (work : ℕ)
    : Prop extends Produced bands es where
  output : log.Output bands work

theorem PayloadRun.recordedAccountWired {w : EdgeWindows S U} {p q : End} {s bands work}
    (run : PayloadRun w p q s bands work) (model : RoofSite S T U H p.point.1 q.point.1) :
    ∃ (events : List Event) (log : RecordedEvents w p q s events), EventList w p q events ∧ Subdivision S T H p.point.1 q.point.1 events ∧
      work + (bands.map StoredBand.credit).sum ≤ s.credit+21*events.length+1 ∧ log.Production bands work := by
  induction run with
  | zero eq => exact ⟨[],.stop ..,⟨by simp,by simp,by simp,by simp,by simp⟩,.stop ..,by simp,⟨Produced.empty,.inl ⟨eq,rfl,rfl⟩⟩⟩
  | suspend f a ord rows =>
    refine ⟨[],.stop ..,⟨by simp,by simp,by simp,by simp,by simp⟩,.stop ..,?_,⟨Produced.single _,.inr ⟨f,a,ord,rows,rfl,rfl⟩⟩⟩
    simpa [StoredBand.credit] using a.charge
  | @select s p q F m G n f a c origin l r left right il ir =>
    obtain ⟨L,lv,lh,ls,lc,lsize⟩ := il (model.restrict le_rfl r.1.le)
    obtain ⟨R,rv,rh,rs,rc,rsize⟩ := ir (model.restrict l.1.le le_rfl)
    let e : Event := .selected p.point.1 q.point.1 a.row c
    have loc : a.row.p.1 ∈ Ioo p.point.1 q.point.1 := by
      rw [←origin]; exact ⟨l.1,r.1⟩
    have shot := shoot_pivot w a.row c origin l r model
    have geom := adjacentEvents e lh rh ⟨origin,shot.1,shot.2.1,Ioo_subset_Icc_self loc⟩ rfl rfl
      (congrArg Prod.fst origin).le (congrArg Prod.fst origin).symm.le loc ⟨p.exits_ordered _ l,(SiteEnd.selected c).exits_ordered _ r⟩
    refine ⟨_,.selected a c origin l r lv rv,geom,.selected _ _ a.row c origin loc ls rs,?_,⟨Produced.select (p:=p) (q:=q) c
      lsize.toProduced rsize.toProduced ((left.endpoint_names l.1).2 (List.mem_singleton_self c)),
      ⟨F,G,m,n,lsize.output,rsize.output,rfl,rfl⟩⟩⟩
    have charge := a.charge
    simp only [PayloadState.fresh_credit] at lc rc
    simp; omega
  | @invert s p q F m G n f a e g hit _ _ il ir =>
    have loc : a.row.p.1 ∈ Ioo p.point.1 q.point.1 :=
      ⟨hit.left.1.trans_lt hit.left.2,hit.right.1.trans_le hit.right.2⟩
    obtain ⟨L,lv,lh,ls,lc,lsize⟩ := il (model.restrict le_rfl (hit.left.2.trans loc.2).le)
    obtain ⟨R,rv,rh,rs,rc,rsize⟩ := ir (model.restrict (loc.1.trans hit.right.1).le le_rfl)
    let event : Event := .inverted p.point.1 q.point.1 a.row e g
    have leL : p.toRight.1 ≤ e.point.1 := by
      cases p with
      | equality => exact hit.left.1
      | selected c =>
        have strict := lt_of_le_of_ne hit.left.1 (e.no_vertex c.rays.vertex)
        exact le_of_not_gt (fun bad => e.outside_selected c ⟨c.origin_mem.1.trans_lt strict,bad⟩)
    have leR : g.point.1 ≤ q.toLeft.1 := by
      cases q with
      | equality => exact hit.right.2
      | selected c =>
        have strict := lt_of_le_of_ne hit.right.2 (g.no_vertex c.rays.vertex).symm
        exact le_of_not_gt (fun bad => g.outside_selected c ⟨bad,strict.trans_le c.origin_mem.2⟩)
    have geom := adjacentEvents event lh rh hit rfl rfl hit.left.2.le hit.right.1.le loc ⟨leL,leR⟩
    refine ⟨_,.inverted a e g hit lv rv,geom,.inverted _ _ a.row e g hit.left hit.right ls rs,?_,⟨Produced.invert (p:=p) (q:=q) e g
      lsize.toProduced rsize.toProduced,⟨F,G,m,n,lsize.output,rsize.output,rfl,rfl⟩⟩⟩
    have charge := a.charge
    have trimL := trim_credit .high e.point.1 a.left
    have trimR := trim_credit .low g.point.1 a.right
    simp only [PayloadState.fresh_credit] at lc rc
    simp [StoredBand.credit]; omega

theorem PayloadRun.recordedAccountChosen {w : EdgeWindows S U} {p q : End} {s bands work}
    (run : PayloadRun w p q s bands work) (model : RoofSite S T U H p.point.1 q.point.1) :
    ∃ (events : List Event) (_ : RecordedEvents w p q s events), EventList w p q events ∧ Subdivision S T H p.point.1 q.point.1 events ∧
      work + (bands.map StoredBand.credit).sum ≤ s.credit+21*events.length+1 ∧ Produced bands events := by
  obtain ⟨es,log,ord,sub,charge,out⟩ := run.recordedAccountWired model
  exact ⟨es,log,ord,sub,charge,out.toProduced⟩

theorem PayloadRun.recordedAccountSize {w : EdgeWindows S U} {p q : End} {s bands work}
    (run : PayloadRun w p q s bands work) (model : RoofSite S T U H p.point.1 q.point.1) :
    ∃ (events : List Event) (_ : RecordedEvents w p q s events), EventList w p q events ∧ Subdivision S T H p.point.1 q.point.1 events ∧
      work + (bands.map StoredBand.credit).sum ≤ s.credit+21*events.length+1 ∧ bands.length≤2*events.length+1 := by
  obtain ⟨es,recorded,ordered,plan,paid,produced⟩ := run.recordedAccountChosen model
  exact ⟨es,recorded,ordered,plan,paid,produced.size⟩

theorem PayloadRun.recordedAccount {w : EdgeWindows S U} {p q : End} {s bands work}
    (run : PayloadRun w p q s bands work) (model : RoofSite S T U H p.point.1 q.point.1) :
    ∃ (events : List Event) (_ : RecordedEvents w p q s events), EventList w p q events ∧ Subdivision S T H p.point.1 q.point.1 events ∧
      work + (bands.map StoredBand.credit).sum ≤ s.credit+21*events.length+1 := by
  obtain ⟨es,proof_,ordered,plan,cost,_⟩ := run.recordedAccountSize model
  exact ⟨es,proof_,ordered,plan,cost⟩

theorem PayloadRun.account {w : EdgeWindows S U} {p q : End} {s bands work}
    (run : PayloadRun w p q s bands work) (model : RoofSite S T U H p.point.1 q.point.1) :
    ∃ events : List Event, EventList w p q events ∧ Subdivision S T H p.point.1 q.point.1 events ∧
      work + (bands.map StoredBand.credit).sum ≤ s.credit+21*events.length+1 := by
  obtain ⟨ev,_,geom,plan,cost⟩ := run.recordedAccount model
  exact ⟨ev,geom,plan,cost⟩

theorem PayloadRun.located {p q : End} {s bands work}
    (run : PayloadRun W p q s bands work) (model : RoofSite S T U H p.point.1 q.point.1)
    (inner : AlignedArray (UpperChain S) p.point.1 q.point.1) (outer : AlignedArray (UpperChain U) p.point.1 q.point.1) :
    ∃ (events : List Event) (iv : List (EventViews (UpperChain S))) (ov : List (EventViews (UpperChain U))) (iw ic ow oc : ℕ),
      EventList W p q events ∧ ArraySubdivision (upperChain_increasing S) inner events iv iw ic ∧
      ArraySubdivision (upperChain_increasing U) outer events ov ow oc ∧
      inspectAll events iv ov = events.map (fun e => ⟨e.answers.1,e.answers.2,e.work W⟩) ∧
      ((inspectAll events iv ov).map EventAnswer.comparisons).sum + work + (bands.map StoredBand.credit).sum + iw+ic+ow+oc ≤
        s.credit+inner.credit+outer.credit+2*closedColumns (UpperChain U) p.toRight.1 q.toLeft.1+
        2*(UpperChain S).countP (fun z => decide (PhaseEvent.outsideRecord events z))+115*events.length+2 := by
  obtain ⟨events,valid,plan,credit⟩ := run.account model
  obtain ⟨iv,iw,ic,ip⟩ := plan.locate (upperChain_increasing S) inner
  obtain ⟨ov,ow,oc,op⟩ := plan.locate (upperChain_increasing U) outer
  have values := inspectAll_correct ip.each op.each valid.realized
  refine ⟨events,iv,ov,iw,ic,ow,oc,valid,ip,op,values,?_⟩
  rw [values,List.map_map]
  have bound := valid.work_budget sharpWindows_tight (calls:=0) (by omega)
  have a := ip.cost
  have b := op.cost
  change (events.map (PhaseEvent.work W)).sum + work + (bands.map StoredBand.credit).sum + iw+ic+ow+oc ≤ _
  omega

end DCH.Merger
