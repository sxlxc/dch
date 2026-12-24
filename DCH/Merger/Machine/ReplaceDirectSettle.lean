module

public import DCH.Merger.Machine.ReplaceDirectBudget
import Mathlib.Tactic

/-! Settle the repair budget from the measured phases, the consumed list segment and the public return on the same replacement. -/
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


open Reestablish
variable {fields : Spine.Leads} {marks : List MarkedVertex} {labels : List EdgeNames}
  {sta : EdgeTape (UpperChain (I.side (!d)).toFinset) EdgeLabels}
  {mov : EdgeTape (UpperChain (discretize ((I.replace d p L).side d).toFinset G)) EdgeLabels}
  {basis : ColumnArray (UpperChain (I.side (!d)).toFinset)}
  {valid : ∀x,basis.Valid x} {origins : Array ℕ}
local notation "ports_" => endPort (guardOf d selected owners) (publicEvent owners) faces
local notation "valid_" => GuardedArray arr (Prod.fst (SiteEnd.point c)) (Prod.fst (SiteEnd.point e))
local notation "start_" => Spine.address b.point c
local notation "stop_" => Spine.address b.point e
local notation "load_" => Spine.Leads.load fields g d origins start_ stop_ lo hi
local notation "geo_" => WindowGeometry (I:=I) (d:=d) (p:=p) (L:=L) patch

variable {nextTab : CandidateTable ((I.replace d p L).side d).toFinset}
  {rv' : Opposite (K:=K) nextTab after_.bands}
  {back : ColumnArray (UpperChain ((I.replace d p L).side d).toFinset)}
  {aux : ReverseFingers} {reverse ticks : ℕ} {k : Cut} {zs : Tape} {links : Links.Store}
  {built : List (HeldSegment (I.side (!d)).toFinset K nextTab)}
local notation "fetch_" => ReverseFingers.reader aux (Store.heap v) d
local notation "access_" => ReverseFingers.guard aux faces
local notation "win_" => Spine.Window a.point b.point c.point e.point
  (inward view false c.point) (inward view true e.point) k
local notation "ledger_" => Spine.Ledger patch view rv back nextTab access_ fetch_ built src reverse g
  start_ stop_ (Cut.fresh k) links (Cut.old k) zs ticks

variable {u : Mem} {items : Point→ℕ} {fee : ℕ}
local notation "pick_" => markerReader g ids (Spine.address b.point c) (Spine.address b.point e)
local notation "batch_" => Difference.Batch pick_ d v inner_ image (originalId I addr) u items fee
local notation "pub_" => publicAfter I addr items
local notation "change_" => finiteTags (J) \ finiteTags I

variable {csp volume forward previous scale loadTime extra dispatch : ℕ} {cache : Spine.Cache}
local notation "selOld" => Sites.selected whole ∪ Finset.image PointCertificate.origin (Opposite.selections rv)
local notation "selNew" => Sites.selected after_ ∪ Finset.image PointCertificate.origin (Opposite.selections rv')

local notation "nextSrc" => fun g => SharedHandle.Creation.cells g (post.chain false) (post.chain true)
variable {result : CallResult (Difference.State d)} {loc : LocatorTable}
  {es' : List Item} {dest : Tagged→ℕ} {now : Ray→Option RayRow} {newAtlas : Atlas (I.replace d p L) (fun g => SharedHandle.Creation.cells g (post.chain false) (post.chain true))}

local notation "returned_" => Difference.Returned post v patch rv rv' g ids view image room dir addr
  u items fee csp result loc es' dest now newAtlas

local notation "potBefore" => directPotential I d (Sites.selected whole)
 (Finset.image PointCertificate.origin (Opposite.selections rv))
 (Sites.energy whole) (Opposite.energy rv) csp scale (Spine.credit whole rv)
local notation "potAfter" => directPotential (J) d (Sites.selected after_)
 (Finset.image PointCertificate.origin (Opposite.selections rv'))
 (Sites.energy after_) (Opposite.energy rv') csp scale (Spine.credit after_ rv')

theorem Difference.Returned.paid (done : returned_) (phase : PhaseStream patch arr work)
    (same : view.fresh=L) (ledger : ledger_)
    (bill : PatchBudget (I:=I) (d:=d) (p:=p) (L:=L) patch rv rv' volume work csp)
    (prefix_ : previous≤scale*(volume+1+L.length))
    (loaded : loadTime≤452)
    (one : forward≤60*work+SplitArray.potential arr.keys.size+9956)
    (initial : SplitArray.potential arr.keys.size≤volume)
    (two : reverse+58*columnPotential S T≤466*work+58*columnPotential S V+179*view.fresh.length+85710)
    (held : ticks+Spine.credit after_ rv'≤Spine.credit whole rv+48*patch.window.live.records.length+
      22368*work+8592*view.fresh.length+4114144)
    (cost : dispatch≤result.time+12*n+6000*(inner_).length+190*k.old.length+151*k.fresh.length+983)
    (spare : extra≤ticks) :
    previous+loadTime+forward+reverse+ticks+dispatch+extra+(potAfter)≤
      (potBefore)+directRate csp scale*(1+L.length+result.output.length) := by
  have len := phase.paid
  rw [phase.length] at len
  rw [same] at two held
  have bound : forward≤60*work+volume+9956 := by omega
  unfold directPotential dualPotential replacementPotential
  rw [fixedSide]
  exact direct_amortize prefix_ loaded bound len two held ledger.cost
    (interior_le _) cost spare bill.charge done.time

theorem WindowGeometry.braced (x : geo_) (fr : FringeInput part rv view lo hi T)
    (br : a.toRight.1≤lo.1 ∧ hi.1≤b.toLeft.1) (ready : Exchange.Ready whole rv) :
    Exchange.Braced first last K :=
  Exchange.Braced.anchored ready.boundaries
    ⟨fr.gp,fr.dis,x.cuts,fun z m => (fr.rev z m).shrink fr.shrink Set.Subset.rfl⟩
    fr.edit fr.left fr.right x.sameLow x.sameHigh br.1 br.2

end DCH.Merger.Physical.PaperReplace
