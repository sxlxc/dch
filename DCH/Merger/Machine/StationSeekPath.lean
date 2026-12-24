module

public import DCH.Merger.GuardLanding
public import DCH.Merger.Machine.StationSeek
import Mathlib.Tactic

/-! A local slice of the station line supplies both walks. Only the subsequence between the initial station and the sought guard must be followed. -/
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

theorem directions (line : holds site) :
    (a::site.records).IsChain (Joined book n true) ∧
    (a::site.records).reverse.IsChain (Joined book n false) := by
  have run := ((station_iff site).mp line).walk
  simp only [keys,List.isChain_map] at run
  exact ⟨run.imp fun _ _ h => h.1,List.isChain_reverse.mpr (run.imp fun _ _ h => h.2)⟩

theorem last_site (site : Sites tab a b) : ∃es,(a::site.records).reverse=b::es := by
  induction site with
  | done => exact ⟨[],rfl⟩
  | @step a c b cell rest ih =>
    obtain ⟨es,h⟩ := ih
    exact ⟨es++[a],by rw [Sites.records,List.reverse_cons,h];rfl⟩

theorem Exits.Valid.slice (labels : data.Valid n site) (part : site.Local p q) :
    data.Valid n part.live := by
  intro z m
  apply labels
  rw [part.same,Sites.append_records,Sites.append_records,←List.cons_append]
  rcases List.mem_cons.mp m with rfl|member
  · exact List.mem_append_left _ part.before.last_record
  · exact List.mem_append_right _ (List.mem_append_left _ member)

theorem Exits.Valid.split {pre : Sites tab a p} {rest : Sites tab p b}
    (labels : data.Valid n (pre.append rest)) : data.Valid n pre ∧ data.Valid n rest := by
  unfold Valid at labels
  rw [Sites.append_records,←List.cons_append] at labels
  refine ⟨fun z m => labels _ (List.mem_append_left _ m),fun z m => labels _ ?_⟩
  rcases List.mem_cons.mp m with rfl|m
  · exact List.mem_append_left _ pre.last_record
  · exact List.mem_append_right _ m

theorem backwards (line : holds site) (labels : data.Valid n site)
    (near : eligible false h a) (enough : site.records.length<fuel) :
    ∃u∈a::site.records,eligible false h u ∧
      (seek book data false h fuel (n.atSite b)).ret=some (n.atSite u) := by
  obtain ⟨es,eq⟩ := last_site site
  have mem (p : End) : p∈b::es ↔ p∈a::site.records := by rw [←eq,List.mem_reverse]
  have path := (directions line).2
  rw [eq] at path
  have length_ := congrArg List.length eq
  simp only [List.length_reverse,List.length_cons] at length_
  obtain ⟨u,m,hit⟩ := seek_hit (fuel:=fuel) (by omega) path
    (fun p mp => labels _ ((mem p).mp mp)) ⟨_,(mem _).mpr List.mem_cons_self,near⟩
  exact ⟨u,(mem _).mp m,hit⟩

theorem forwards (line : holds site) (labels : data.Valid n site)
    (near : eligible true h b) (enough : site.records.length<fuel) :
    ∃u∈a::site.records,eligible true h u ∧
      (seek book data true h fuel (n.atSite a)).ret=some (n.atSite u) :=
  seek_hit enough (directions line).1 labels ⟨_,site.last_record,near⟩

end Stations

end DCH.Merger.Physical.PaperReplace
