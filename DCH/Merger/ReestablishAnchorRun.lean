module

public import DCH.Merger.ReestablishAnchorQuery
public import DCH.Merger.ReestablishPayloads
import Mathlib.Tactic

/-! Refine the outward neighbor of a selected replacement anchor on its
actual old search state. Every new ray search is recorded and its
selection is retained by the returned subarchive. -/

@[expose] public section
noncomputable section
namespace DCH.Merger.Historical
open Set Overlay TreeSplitter OracleArray
open scoped Classical
variable {S V T : Finset Point} {G : Finset Shortcut} {tab : CandidateTable V} {v : SpliceView} {l r : Point} {side : Bool}
local notation "Old" => SiteEnd V S G
local notation "New" => SiteEnd T S G
local notation "D" => discretize S G
local notation "W" => sharpWindows T D

structure AnchorLog (tab : CandidateTable T) (p q : New) (full : Slice (SiteInput T)) where
  query : AnchorQuery tab p q full
  ready : HeldSites tab p q
  bands : List (StoredBand T S G)
  work : ℕ
  run : PayloadRun W p q query.start bands work
  events : List (PhaseEvent T S G)
  records : RecordedEvents W p q query.start events
  ordered : EventList W p q events
  produced : records.Production bands work
  retained : KeptPayloads tab bands ready
  kept : PhaseEvent.selections events⊆ready.origins

theorem ReverseWing.adjust {p q : Old} {p' q' : New} (w : ReverseWing v V T l r side)
    (hp : ReverseWing.OnWing (d:=side) (l:=l) (r:=r) p.point.1) (hq : ReverseWing.OnWing (d:=side) (l:=l) (r:=r) q.point.1)
    (u : SameSourceEnd p p') (z : SameSourceEnd q q') (arc : Archived tab p q) (rows : CandidateTable T)
    (old : RoofSite V S D G p.point.1 q.point.1) (model : RoofSite T S D G p'.point.1 q'.point.1)
    (gp : GeneralPosition (V∪S : Finset Point)) (dis : Disjoint V S) (cuts : ∀ h∈G, h.Local (upperClosure V) (upperClosure S))
    (shrunk : upperClosure T⊆upperClosure V) :
    let full := rebase (d:=side) (v:=v) rows arc.saved.rows
    ∃ log : AnchorLog rows p' q' full, ReusesSearch p q arc.saved full log.query.start ∧ log.query.start.credit=arc.cell.energy ∧
      log.work+log.ready.energy+(log.events.map (PhaseEvent.work W)).sum ≤
        arc.cell.energy+2+37*(PhaseEvent.selections log.events).card+2*closedColumns (UpperChain D) p'.toRight.1 q'.toLeft.1 := by
  let full := rebase (d:=side) (v:=v) rows arc.saved.rows
  obtain ⟨geom,frame,keys,size⟩ := w.rebase_closed arc.saved.rows arc.valid.1 arc.frame hp hq arc.valid.2.1.1.le rows
  have shape : SliceRows p'.point q'.point full := u.point ▸ z.point ▸ geom
  obtain ⟨job,reuse,bank⟩ := anchor_query u z arc (rows:=rows) full shape keys size old gp dis cuts shrunk
  have order := u.ordered z shrunk arc.valid.2.1
  have initialRows : SliceRows p'.point q'.point job.start.rows := by rw [job.source]; exact shape
  obtain ⟨bands,work,run⟩ := refinePayload W p' q' job.start initialRows (.inr order) model job.query
  obtain ⟨tile,sound⟩ := run.certificate model
  have weak (x : ℝ) (pos : x∈Icc p'.point.1 q'.point.1) : roof (UpperChain T) x≤roof (UpperChain D) x := by
    have top : (x,roof (UpperChain T) x)∈upperClosure T := closure_iff_roof.mpr ⟨model.innerSpan _ pos,le_rfl⟩
    exact (closure_iff_roof.mp (shrunk top)).2.trans (arc.bandSound old x (u.point ▸ z.point ▸ pos))
  have clean (e f : EdgeEquality T S G) (mem : StoredBand.inverted e f∈bands) : False := by
    obtain ⟨ll,w,rr⟩ := tile.in_range.2 _ (List.mem_map_of_mem mem)
    change p'.point.1≤e.point.1 at ll
    change e.point.1<f.point.1 at w
    change f.point.1≤q'.point.1 at rr
    obtain ⟨x,lo,hi⟩ := exists_between w
    exact ((sound _ mem).2 x ⟨lo,hi⟩).not_ge (weak x ⟨ll.trans lo.le,hi.le.trans rr⟩)
  obtain ⟨sites,saved⟩ := run.saved clean
  have orig : CandidateFrame rows p'.point q'.point job.start.rows := by
    rw [job.source]
    exact u.point ▸ z.point ▸ frame
  have frames := run.archives rows orig
  obtain ⟨held,retained,ebank⟩ := saved.keep_payloads (fun a b h mem => (frames _ _ _ mem).2)
  have value := ebank.trans (congrArg List.sum (run.open_credits job.openStart))
  obtain ⟨es,recorded,ordered,_,paid,produced⟩ := run.recordedAccountWired model
  let log : AnchorLog rows p' q' full := ⟨job,held,bands,work,run,es,recorded,ordered,produced,retained,retained.origins ▸ produced.kept⟩
  refine ⟨log,reuse,bank,?_⟩
  change work+held.energy+(es.map (PhaseEvent.work W)).sum ≤ arc.cell.energy+2+37*(PhaseEvent.selections es).card+2*closedColumns (UpperChain D) p'.toRight.1 q'.toLeft.1
  have num := ordered.streak_count held model
  have none := (ordered.on_streak held model).1
  have visits : (UpperChain T).countP (fun t => decide (PhaseEvent.outsideRecord es t))=0 := by simp [none]
  have ray := ordered.work_budget sharpWindows_tight (calls:=0) (by omega)
  change (es.map (PhaseEvent.work W)).sum+0 ≤ 2*closedColumns (UpperChain D) p'.toRight.1 q'.toLeft.1+2*(UpperChain T).countP (fun t => decide (PhaseEvent.outsideRecord es t))+16*es.length+1 at ray
  rw [visits] at ray
  omega

end DCH.Merger.Historical
