module

public import DCH.Merger.ReestablishJoinCharge
import Mathlib.Tactic

/-! After the first joined split, each inclusive child refines by ordinary
payload queries. The covered rows and their actual saved search state
form the input archive for the next replacement. -/

@[expose] public section
noncomputable section
namespace DCH.Merger
open Set Overlay TreeSplitter OracleArray
variable {S T : Finset Point} {G : Finset Shortcut}
local notation "C" => PointCertificate T S G
local notation "End" => SiteEnd T S G
local notation "D" => discretize S G

theorem Refines.polarity {p q : C} {read xs s added work} (run : Refines read p q xs s added work)
    (model : RoofSite T S D G p.origin.1 q.origin.1) :
    ∀ x∈Icc p.origin.1 q.origin.1, roof (UpperChain T) x≤roof (UpperChain D) x := by
  induction run with
  | @suspend p q xs s later colors bits ord hm called gap =>
    exact fun x h => model.normal_polarity (p:=.selected p) (q:=.selected q) (.tangent p q gap.some) h
  | @select p q xs s c bits ord hm a b x v called org key sl sr _ _ _ _ _ _ first second =>
    have lv := p.origin_mem.2.trans_lt (sl.trans_le v.origin_mem.1)
    have rv := v.origin_mem.2.trans_lt (sr.trans_le q.origin_mem.1)
    intro z hz
    rcases le_total z v.origin.1 with le|ge
    · exact first (model.restrict le_rfl rv.le) z ⟨hz.1,le⟩
    · exact second (model.restrict lv.le le_rfl) z ⟨ge,hz.2⟩

structure JoinedArm (table : CandidateTable T) (p q : C) (s : Slice (SiteInput T)) where
  bands : List (StoredBand T S G)
  work : ℕ
  run : PayloadRun (sharpWindows T D) (.selected p) (.selected q) (.fresh s) bands work
  sites : StoredSites (.selected p) (.selected q)
  saved : Saved bands sites
  tiles : Band.Tiles p.origin.1 q.origin.1 (bands.map StoredBand.band)
  sound : ∀ b∈bands, b.Valid ∧ b.band.Sound D
  frames : ∀ a b h, StoredBand.normal a b h∈bands → CandidateFrame table a.point b.point h.rows
  events : List (PhaseEvent T S G)
  records : RecordedEvents (sharpWindows T D) (.selected p) (.selected q) (.fresh s) events
  geometry : EventList (sharpWindows T D) (.selected p) (.selected q) events
  subdivision : Subdivision T S G p.origin.1 q.origin.1 events
  produced : records.Production bands work
  charge : work+(bands.map StoredBand.credit).sum ≤ sliceCredit s+21*events.length+1

theorem JoinedArm.build {table : CandidateTable T} {p q : C} {s : Slice (SiteInput T)}
    (rows : SliceRows p.origin q.origin s) (frame : CandidateFrame table p.origin q.origin s)
    (sep : p.right.1<q.left.1) (model : RoofSite T S D G p.origin.1 q.origin.1)
    (weak : ∀ x∈Icc p.origin.1 q.origin.1, roof (UpperChain T) x≤roof (UpperChain D) x) :
    Nonempty (JoinedArm table p q s) := by
  have ord : (SiteEnd.selected p).Ordered (.selected q) := ⟨p.origin_mem.2.trans_lt (sep.trans_le q.origin_mem.1),sep⟩
  obtain ⟨bands,work,run⟩ := refinePayload (sharpWindows T D) (.selected p) (.selected q) (.fresh s) rows (.inr ord) model (.fresh rows)
  obtain ⟨tile,sound⟩ := run.certificate model
  have clean (e f : EdgeEquality T S G) (mem : StoredBand.inverted e f∈bands) : False := by
    obtain ⟨ll,w,rr⟩ := tile.in_range.2 _ (List.mem_map_of_mem mem)
    change p.origin.1≤e.point.1 at ll
    change e.point.1<f.point.1 at w
    change f.point.1≤q.origin.1 at rr
    obtain ⟨x,lo,hi⟩ := exists_between w
    exact ((sound _ mem).2 x ⟨lo,hi⟩).not_ge (weak x ⟨ll.trans lo.le,hi.le.trans rr⟩)
  obtain ⟨sites,saved⟩ := run.saved clean
  obtain ⟨events,records,geometry,subdivision,charge,produced⟩ := run.recordedAccountWired model
  exact ⟨⟨bands,work,run,sites,saved,tile,sound,fun a b h m => (run.archives table frame a b h m).2,events,records,geometry,subdivision,produced,charge⟩⟩

end DCH.Merger
