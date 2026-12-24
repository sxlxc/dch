module

public import DCH.Merger.GuardLanding
public import DCH.Merger.Machine.StationSeekPath
import Mathlib.Tactic

/-! A tied exit is harmless. A successful test before the designated nearest site reaches the same extreme column and is itself a legal guard. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace
open PointerMachine FingerTree.Code SourceSplice SharedHandle SharedHandle.Alignment SharedHandle.Creation BridgeCode TwoSource
open BridgeCode.Capture BridgeCode.RepairBatch BridgeCode.RayScan BridgeCode.CertificateDifference Overlay
open FiniteQueue (Ticket)
open EqualityIndex Historical GuardIndex Cslib.Algorithms.Lean
open scoped Classical


namespace Stations

variable {book out : StationStore} {i j k : ℕ}

open Overlay
variable {S T V : Finset Point} {G H : Finset Shortcut} {tab : CandidateTable S}
  {a b c : SiteEnd S T G} {site : Sites tab a b} {v : StationSeed}
  {x y : SiteKey} {ks : List SiteKey}

variable {p q r : SiteEnd S T G} {part : site.Local p q} {n : Names}
  {g : Bool} {h : ℝ} {fuel : ℕ} {es : List (SiteEnd S T G)}
local notation "End" => SiteEnd S T G

variable {data : Exits}
local notation "holds" => StationLine book (Names.atSite n) (Names.port n)

theorem entry_mem (site : Sites tab a b) (p : End) (m : p∈a::site.records) :
    a.point.1≤p.point.1 ∧ p.point.1≤b.point.1 := by
  rcases List.mem_cons.mp m with rfl|m
  · exact ⟨le_rfl,site.order⟩
  · exact ⟨(site.record_range _ m).1.le,(site.record_range _ m).2⟩

theorem interval_member (part : site.Local p q) {u : End} (m : u∈p::part.live.records) :
    u∈ends site.certs site.equalities := by
  rcases List.mem_cons.mp m with rfl|m
  · rw [site.index,part.same,Sites.append_records,←List.cons_append]
    exact List.mem_append_left _ part.before.last_record
  · exact part.indexed _ m

theorem monotone_faces (site : Sites tab a b) :
    a.toRight.1≤b.toRight.1 ∧ a.toLeft.1≤b.toLeft.1 := by
  have lo (t : End) : t.toLeft.1≤t.point.1 := neg_le_neg_iff.mp (owner_before true t)
  have hi (t : End) : t.point.1≤t.toRight.1 := owner_before false t
  rcases List.mem_cons.mp site.last_record with rfl|mem
  · exact ⟨le_rfl,le_rfl⟩
  have f := a.exits_ordered b ((List.pairwise_cons.mp site.sorted_entries).1 _ mem)
  exact ⟨f.trans ((lo b).trans (hi b)),(lo a).trans ((hi a).trans f)⟩

theorem seek_low (line : holds site) (labels : data.Valid n site) (part : site.Local p q)
    (mem : r∈p::part.live.records) (cap : part.live.records.length≤24)
    (near : Nearest false site.certs site.equalities p h) :
    ∃u,Nearest false site.certs site.equalities u h ∧
      (seek book data false h 25 (n.atSite r)).ret=some (n.atSite u) := by
  obtain ⟨pre,post,split⟩ := part.live.splitAt r mem
  have links := (line.slice part).2.1
  have fields := labels.slice part
  rw [split] at links fields cap
  rw [Sites.append_records,List.length_append] at cap
  obtain ⟨u,m,hit,read_⟩ :=
    backwards links.split.1 fields.split.1 (h:=h) (fuel:=25) near.2.1 (by omega)
  have here : u∈p::part.live.records := by
    rw [split,Sites.append_records,←List.cons_append]
    exact List.mem_append_left _ m
  obtain ⟨u_,_,_⟩ := pre.splitAt u m
  refine ⟨u,⟨interval_member part here,hit,?_⟩,read_⟩
  exact fun z mz pos => (near.2.2 z mz pos).trans (monotone_faces u_).1

theorem seek_high (line : holds site) (labels : data.Valid n site) (part : site.Local p q)
    (mem : r∈p::part.live.records) (cap : part.live.records.length≤24)
    (near : Nearest true site.certs site.equalities q h) :
    ∃u,Nearest true site.certs site.equalities u h ∧
      (seek book data true h 25 (n.atSite r)).ret=some (n.atSite u) := by
  obtain ⟨pre,post,split⟩ := part.live.splitAt r mem
  have links := (line.slice part).2.1
  have fields := labels.slice part
  rw [split] at links fields cap
  rw [Sites.append_records,List.length_append] at cap
  obtain ⟨u,m,hit,read_⟩ :=
    forwards links.split.2 fields.split.2 (h:=h) (fuel:=25) near.2.1 (by omega)
  have here : u∈p::part.live.records := by
    rcases List.mem_cons.mp m with rfl|m
    · exact mem
    · rw [split,Sites.append_records]
      exact List.mem_cons_of_mem _ (List.mem_append_right _ m)
  obtain ⟨_,u_,_⟩ := post.splitAt u m
  refine ⟨u,⟨interval_member part here,hit,?_⟩,read_⟩
  exact fun z mz pos => (near.2.2 z mz pos).trans (neg_le_neg (monotone_faces u_).2)

end Stations

end DCH.Merger.Physical.PaperReplace
