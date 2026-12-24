module

public import DCH.Merger.Machine.ReplaceStationSeeds

/-! Resolve the station payloads using exactly the ordered reply queue issued at the equality update. The old payloads on both untouched wings remain valid. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace
open PointerMachine FingerTree.Code SourceSplice SharedHandle SharedHandle.Alignment SharedHandle.Creation BridgeCode TwoSource
open BridgeCode.Capture BridgeCode.RepairBatch BridgeCode.RayScan BridgeCode.CertificateDifference Overlay
open FiniteQueue (Ticket)
open CertificateEventDelta EqualityIndex Historical GuardIndex LostEquality Publish
open scoped Classical

variable {was : Storage} {t v : Mem} {I : Inputs} {d : Bool} {p : Point} {L : List Point} {root l r : ℕ}
  {A B : List Cell} {es : List Item} {xs : List Cell} {slots : Bool→Point→Bool→Option ℕ}
  {post : SplicePost was t I d p L root l r A B es xs slots} {prior room : Point→Bool→ℕ}
local notation "J" => I.replace d p L

variable {s : Mem} {dir : ℕ} {addr : Tagged→ℕ} {old : Ray→Option RayRow}
  {lost born : List Row} {ent : BridgeEntry post prior v room} {atlas : Atlas I (fun g => SharedHandle.Creation.cells g A B)}
local notation "before_" => BridgeImage was I root l r A B es prior dir addr old atlas

local notation "S" => List.toFinset (Inputs.side I (!d))
local notation "V" => List.toFinset (Inputs.side I d)
local notation "T" => List.toFinset (Inputs.side J d)
variable {G : Finset Shortcut} {table : CandidateTable (I.side (!d)).toFinset} {a b c e : SiteEnd (I.side (!d)).toFinset (I.side d).toFinset G}
  {whole : Sites table a b} {part : whole.Local c e} {first last : SiteEnd (I.side (!d)).toFinset ((I.replace d p L).side d).toFinset G}
  {after_ : Sites table first last} {n : ℕ} {patch : ArchivePatch part after_ n}


variable {start : ℕ} {priorRows : List SiteRow} {selected : Point→ℕ} {owners : Point→OwnerPair} {faces : Point→EndRow}
variable {tr : RecordTrace (I:=I) (d:=d) (p:=p) (L:=L) patch} {h : Storage}
local notation "traced_" => RecordTrace.Valid tr post v start priorRows selected owners faces room dir addr h
local notation "trOwners" => publishedPairs I owners (RecordTrace.items tr)
local notation "trFaces" => WindowPlan.nextFaces (RecordTrace.plan tr)
local notation "trPublic" => publicEvent trOwners
local notation "trGuards" => guardOf d selected trOwners

open Stations Cslib.Algorithms.Lean
variable {book : StationStore} {idx : Seeds}
local notation "oldN" => Stations.directory d selected owners faces
local notation "nextN" => Stations.directory d selected trOwners trFaces
local notation "a₀" => Prod.fst patch.low.point
local notation "a₁" => Prod.fst patch.high.point
local notation "orig_" => guardOf d selected owners
local notation "fetch_" => sourceRef orig_ (publicEvent owners) faces (RecordTrace.edges tr) a₀ a₁
local notation "answers_" => requestAt a₀ a₁ (fun q => Binding.out (RecordTrace.items tr q))
local notation "inner_" => EqualityIndex.interior patch.window.live
local notation "oldLine" => StationLine book (Names.atSite oldN) (Names.port oldN) whole
local notation "newLine" store:max => StationLine store (Names.atSite nextN) (Names.port nextN) after_
local notation "lo_" => Prod.fst patch.old.low.point
local notation "hi_" => Prod.fst patch.old.high.point

theorem RecordTrace.Valid.wings (run : traced_) (events : Recorded I whole) :
    ∀k,k∈Stations.keys patch.old.front ∨ k∈Stations.keys patch.old.back →
      Names.dataFor nextN k=Names.dataFor oldN k := by
  have stable (z : SiteEnd S V G) (m : z∈a::whole.records)
      (off : ¬(lo_<z.point.1 ∧ z.point.1<hi_)) :
      Names.dataFor nextN (ownerKey z)=Names.dataFor oldN (ownerKey z) := by
    cases z with
    | selected => rfl
    | equality g =>
      have neg : ¬(lo_<g.point.1 ∧ g.point.1<hi_) := off
      simp [Names.dataFor,Stations.directory,ownerKey,guardOf,publicEvent,crossingOf,crossingWord,run.fresh,
        updatedFaces,neg,publishedPairs,events g m]
  have eq : whole.records=patch.old.front.records++(patch.old.localPart.live.records++patch.old.back.records) := by
    exact (congrArg Sites.records patch.old.localPart.same).trans
      ((Sites.append_records ..).trans (congrArg (List.append _) (Sites.append_records ..)))
  intro k m
  rcases m with pre|tail
  · obtain ⟨z,m,rfl⟩ := List.mem_map.mp pre
    apply stable z
    · rw [eq,←List.cons_append]
      exact List.mem_append_left _ m
    · rcases List.mem_cons.mp m with rfl|h
      · exact fun val => patch.old.front.order.not_gt val.1
      exact fun val => (patch.old.front.record_range _ h).2.not_gt val.1
  · obtain ⟨z,m,rfl⟩ := List.mem_map.mp tail
    apply stable z
    · rw [eq]
      rcases List.mem_cons.mp m with rfl|h
      · have last_ := patch.old.localPart.live.last_record
        rcases List.mem_cons.mp last_ with e|later
        · rw [←List.cons_append]
          exact List.mem_append_left _ (by rw [e];exact patch.old.front.last_record)
        exact List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_append_left _ later))
      exact List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_append_right _ h))
    · rcases List.mem_cons.mp m with rfl|h
      · exact fun val => (lt_irrefl _ val.2)
      exact fun val => (patch.old.back.record_range _ h).1.asymm val.2

theorem RecordTrace.Valid.ports (run : traced_)
    (ok : I.Legal) (legal : LegalReplace I d p L) (gp : GeneralPosition I.points) (ex : exclusive I) :
    fetch_ patch.low=.known (Names.port nextN patch.low) ∧
    ∀z∈patch.window.live.records,Supplied d (fetch_ z) (answers_ z) (Names.port nextN z) := by
  rw [run.fresh]
  refine ⟨?_,fun _ m => tr.plan.toWindowGeometry.supplied ok legal gp ex run.bracket run.resolve m⟩
  rw [source_saved _ _ _ _ _ _ (by simp)]
  exact congrArg PhaseRef.known (tr.plan.toWindowGeometry.reuse_port
    (owners:=owners) (items:=tr.items) (selected:=selected) (faces:=faces)
    ok legal gp ex run.bracket List.mem_cons_self (by simp)).symm

end DCH.Merger.Physical.PaperReplace
