module

public import DCH.Merger.ReestablishJoinedStore
import Mathlib.Tactic

/-! A stored reverse streak tiles its full interval by genuine gap
certificates. Its event log contains only newly selected pivots, so
inversion scans contribute no visited records to its cost. -/

@[expose] public section
noncomputable section
namespace DCH.Merger
open Set Overlay TreeSplitter
open scoped Classical
variable {S T : Finset Point} {G K : Finset Shortcut} {table : CandidateTable T}
local notation "End" => SiteEnd T S K
local notation "C" => PointCertificate T S K
local notation "D" => discretize S K
local notation "W" => sharpWindows T D

def HeldCell.clear {p q : End} : HeldCell table p q → SlabWitness T S K p.toRight q.toLeft
  | .payload a => (SiteEnd.covered_gap p q a.valid.2.1 (a.valid.1.search_covered a.valid.2.2.1 a.valid.2.2.2)).some
  | .joined p q _ s .. => .tangent p q s.tangent.some

def HeldSites.pieces {p q : End} : HeldSites table p q → List (CertifiedPiece S T G K)
  | .done _ => []
  | .step c t => .backward _ _ c.clear::t.pieces

theorem HeldSites.tiles {p q : End} (s : HeldSites table p q) : CertifiedPiece.Tiles (H:=G) p.point.1 q.point.1 s.pieces := by
  induction s with | done => rfl | step c tail ih => exact ⟨rfl,c.order.1,ih⟩

theorem HeldSites.polarity {p q : End} (s : HeldSites table p q) (model : RoofSite T S D K p.point.1 q.point.1) :
    ∀ x∈Icc p.point.1 q.point.1, roof (UpperChain T) x≤roof (UpperChain D) x := by
  induction s with
  | done p =>
    intro x h
    have eq := h.1.antisymm h.2
    exact eq ▸ model.endpoint_height p ⟨le_rfl,le_rfl⟩
  | @step p q r c t ih =>
    intro x h
    rcases le_total x q.point.1 with le|ge
    · exact (model.restrict le_rfl t.order).normal_polarity c.clear ⟨h.1,le⟩
    · exact ih (model.restrict c.order.1.le le_rfl) x ⟨ge,h.2⟩

theorem EventList.on_streak {p q : End} {es} (events : EventList W p q es) (ready : HeldSites table p q) (model : RoofSite T S D K p.point.1 q.point.1) :
    (∀ z, ¬PhaseEvent.outsideRecord es z) ∧ ∀ e∈es, ∃ a b v c, e=.selected a b v c ∧ c.origin=v.p := by
  have selected (e) (h : e∈es) : ∃ a b v c, e=PhaseEvent.selected a b v c ∧ c.origin=v.p := by
    have record := events.realized e h
    have range := Ioo_subset_Icc_self (events.interior e h)
    cases e with
    | selected a b v c => exact ⟨a,b,v,c,rfl,record.1⟩
    | inverted a b v e f => exact ((record.polarity _ ⟨record.left.2,record.right.1⟩).not_ge (ready.polarity model _ range)).elim
  refine ⟨?_,selected⟩
  rintro z ⟨e,mem,inv,_⟩
  obtain ⟨_,_,_,_,rfl,_⟩ := selected _ mem
  cases inv

theorem EventList.streak_count {p q : End} {es} (events : EventList W p q es) (ready : HeldSites table p q) (model : RoofSite T S D K p.point.1 q.point.1) :
    (PhaseEvent.selections es).card=es.length := by
  let cols := es.map (fun e => e.pivot.p)
  have nd : cols.Nodup := List.pairwise_map.mpr (events.pivots.imp (fun h eq => h.ne (congrArg Prod.fst eq)))
  have same : PhaseEvent.selections es=cols.toFinset := by
    ext z
    simp only [PhaseEvent.selections,List.mem_toFinset,List.mem_filterMap,List.mem_map,cols]
    constructor
    · rintro ⟨e,mem,hit⟩
      obtain ⟨a,b,v,c,rfl,origin⟩ := events.on_streak ready model |>.2 e mem
      exact ⟨_,mem,origin.symm.trans (Option.some.inj hit)⟩
    · rintro ⟨e,mem,rfl⟩
      obtain ⟨a,b,v,c,rfl,origin⟩ := events.on_streak ready model |>.2 e mem
      exact ⟨_,mem,congrArg some origin⟩
  rw [same,List.toFinset_card_of_nodup nd,List.length_map]

theorem JoinedLog.no_reversal {p q : C} (log : JoinedLog table p q) (model : RoofSite T S D K p.origin.1 q.origin.1) :
    (∀ z, ¬PhaseEvent.outsideRecord log.events z) ∧ ∀ e∈log.events, ∃ a b v c, e=.selected a b v c ∧ c.origin=v.p := log.ordered.on_streak log.ready model

theorem JoinedLog.selection_count {p q : C} (log : JoinedLog table p q) (model : RoofSite T S D K p.origin.1 q.origin.1) :
    (PhaseEvent.selections log.events).card=log.events.length := log.ordered.streak_count log.ready model

end DCH.Merger
