module

public import DCH.Merger.Machine.ReplaceMarkerWrite
public import DCH.Merger.Machine.ScanReached
import Mathlib.Tactic

/-! Justify both far-port reads from the branches and head
returned by the actual local scan. Restoring the exterior ports
reproduces the original stream used by the writer. -/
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


open ReversePatch
open Cslib.Algorithms.Lean

variable {K : Finset Shortcut} {prevTab : CandidateTable (I.side d).toFinset}
  {rv : Opposite (K:=K) prevTab whole.bands} {g : Links.Store} {ids : Spine.Markers}
  {view : SpliceView} {lo hi : Point}
local notation "inner_" => EqualityIndex.interior patch.window.live
local notation "replies_" => List.map (fun q => Binding.out (RecordTrace.items tr q)) inner_
local notation "inputs_" => List.map (fun q => shells (RecordTrace.edges tr q)) inner_

variable {route outer : Router} {src : SourceStream} {image : Point → Proposal}
  {res : CallResult (StreamState d)}
  {arr : ColumnArray (UpperChain (discretize ((I.replace d p L).side d).toFinset G))}
  {work : ℕ}
local notation "guard_" => guardOf d selected owners
local notation "faces_" => endPort guard_ (publicEvent owners) faces
local notation "ref_" edges_:max => sourceRef guard_ (publicEvent owners) faces edges_
  (Prod.fst (SiteEnd.point (ArchivePatch.low patch))) (Prod.fst (SiteEnd.point (ArchivePatch.high patch)))
local notation "original" edges_:max st:max => packetStream (ref_ edges_) (PhaseStream.margins st) (PhaseStream.raw st)

variable {sta : EdgeTape (UpperChain (I.side (!d)).toFinset) EdgeLabels}
  {mov : EdgeTape (UpperChain (discretize ((I.replace d p L).side d).toFinset G)) EdgeLabels}
  {base : ColumnArray (UpperChain (I.side (!d)).toFinset)} {validBase : ∀x,base.Valid x}
  {book : StationStore} {names : SiteEnd (I.side (!d)).toFinset (I.side d).toFinset G → ℕ}
  {indices : Array ℕ} {input : StationInput} {clock : ℕ}
  {bands : List (SiteBand (I.side (!d)).toFinset ((I.replace d p L).side d).toFinset G)}

theorem Emission.restore
    (emit : Emission patch d selected owners faces image input.route src)
    (read_ : readStream input.route sta mov base validBase part.live arr input.head input.seeds bands src clock)
    (line : StationLine book names faces_ whole) (fixed : indices=(UpperChain S).toArray.map selected)
    (found : (nearStations book d indices (.ptr (names c)) (.ptr (names e)) lo hi).ret=some input)
    (rim : (readOutside book d indices (.ptr (names c)) (.ptr (names e)) lo hi).ret=some outer)
    (bracket : patch.low.point.1<lo.1 ∧ hi.1<patch.high.point.1) :
    ∃array,∃cost,∃phase : PhaseStream patch array cost, outer.attach src=original image phase ∧ patch.old.Reached lo hi := by
  obtain ⟨array,cost,phase,source⟩ := emit
  have cap := phase.oldSize
  simp only [Expanded.localPart,Sites.append_records,List.length_append] at cap
  obtain ⟨⟨i,head,first_,_,routeEq⟩,_⟩ := load_near line d indices part lo hi (by omega)
  cases Option.some.inj (head.symm.trans found)
  have done := branches (l:=lo) (r:=hi) phase read_ first_.1
    (by rw [routeEq]; rfl) (by rw [routeEq]; rfl) source
  rw [patch.lowColumn,patch.highColumn] at bracket
  have eq := (outside_ports line d indices patch.old done bracket).1
  have h : SavedRoute (I:=I) (d:=d) (p:=p) (L:=L) outer patch selected owners faces := by
    rw [Option.some.inj (rim.symm.trans eq)]
    exact ⟨rfl,fixed,patch.lowColumn.symm,patch.highColumn.symm,rfl,rfl⟩
  exact ⟨array,cost,phase,by rw [source];exact replay_margins phase _ (h.borders (edges:=image)) h.low h.high,done⟩

end DCH.Merger.Physical.PaperReplace
