module

public import DCH.Merger.ExtensionRows
public import DCH.Merger.RetainedArchive
import Mathlib.Tactic

/-! Refine an extended reverse boundary through the same payload runner
used by ordinary Phase II. Charge the initial and returned splitters to
the actual old opening block and the fresh suffix or prefix. -/

@[expose] public section
noncomputable section
namespace DCH.Merger
open Set Overlay OracleArray TreeSplitter
open scoped Classical
variable {V T S : Finset Point} {K : Finset Shortcut} {table : CandidateTable V}
local notation "End" => SiteEnd T S K
local notation "D" => discretize S K
local notation "Arr" => ColumnArray (UpperChain T)

structure Extended (tab : CandidateTable T) (arr : Arr) (p q : End) (previous fresh : ℕ) where
  bands : List (StoredBand T S K)
  work : ℕ
  run : PayloadRun (sharpWindows T D) p q (.fresh (tab.interval arr p.point q.point).handle) bands work
  sites : StoredSites p q
  saved : Saved bands sites
  tiles : Band.Tiles p.point.1 q.point.1 (bands.map StoredBand.band)
  sound : ∀ z∈bands, z.Valid ∧ z.band.Sound D
  frames : ∀ a b s, StoredBand.normal a b s∈bands → CandidateFrame tab a.point b.point s.rows
  events : List (PhaseEvent T S K)
  recorded : RecordedEvents (sharpWindows T D) p q (.fresh (tab.interval arr p.point q.point).handle) events
  geometry : EventList (sharpWindows T D) p q events
  produced : recorded.Production bands work
  split_charge : work+(bands.map StoredBand.credit).sum ≤ previous+7*fresh+21*events.length+1
  charge : work+(bands.map StoredBand.credit).sum+(tab.interval arr p.point q.point).work+
      SplitArray.potential (tab.interval arr p.point q.point).rest.keys.size ≤
      previous+7*fresh+21*events.length+SplitArray.potential arr.keys.size+24

theorem extension_refine {p q : End} {V' : Finset Point} (former : Slice (SiteInput V'))
    (k : ℕ) (tab : CandidateTable T) (arr : Arr) (v₁ : arr.Valid p.point.1) (v₂ : arr.Valid q.point.1)
    (ord : p.Ordered q) (model : RoofSite T S D K p.point.1 q.point.1)
    (small : (closedPart (UpperChain T) p.point.1 q.point.1).length∈Icc former.size (former.size+k))
    (weak : ∀ x∈Ioo p.point.1 q.point.1, roof (UpperChain T) x ≤ roof (UpperChain D) x) :
    Nonempty (Extended tab arr p q (sliceCredit former) k) := by
  let handle := (tab.interval arr p.point q.point).handle
  have rows : SliceRows p.point q.point handle := tab.interval_correct arr p.point q.point ord.1.le v₁ v₂
  have length := congrArg List.length rows.points
  simp only [List.length_map,Slice.length_items] at length
  have low : former.size≤handle.size := length ▸ small.1
  have extra : handle.size≤former.size+k := length.trans_le small.2
  have line : sliceCredit handle ≤ sliceCredit former+7*k := by
    have step := SplitterJoin.extend_potential former.size (handle.size-former.size)
    rw [Nat.add_sub_of_le low] at step
    unfold sliceCredit Slice.credit
    omega
  obtain ⟨bands,work,run⟩ := refinePayload (sharpWindows T D) p q (.fresh handle) rows (.inr ord) model (.fresh rows)
  obtain ⟨tiles,sound⟩ := run.certificate model
  have clean (e f : EdgeEquality T S K) (mem : StoredBand.inverted e f∈bands) : False := by
    obtain ⟨ll,w,rr⟩ := tiles.in_range.2 _ (List.mem_map_of_mem mem)
    change p.point.1≤e.point.1 at ll
    change e.point.1<f.point.1 at w
    change f.point.1≤q.point.1 at rr
    obtain ⟨x,lo,hi⟩ := exists_between w
    exact ((sound _ mem).2 x ⟨lo,hi⟩).not_ge (weak x ⟨ll.trans_lt lo,hi.trans_le rr⟩)
  obtain ⟨sites,saved⟩ := run.saved clean
  obtain ⟨events,record,plan,_,cost,produced⟩ := run.recordedAccountWired model
  have frame := CandidateFrame.start tab arr p.point q.point ord.1.le v₁ v₂
  have search := tab.interval_cost arr p.point q.point
  simp only [PayloadState.fresh_credit] at cost
  exact ⟨⟨bands,work,run,sites,saved,tiles,sound,fun a b s mem => (run.archives tab frame a b s mem).2,events,record,plan,produced,by omega,by omega⟩⟩

end DCH.Merger
