module

public import DCH.Merger.Machine.ReplaceDeltaBridge
public import DCH.Merger.Machine.ReplaceLostRefresh
import Mathlib.Tactic

/-! Install public event pointers on newly inserted slots. All markers name the renewed archive, including untouched ones. -/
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


local notation "prev_" => Sites.Local.live (Expanded.localPart (ArchivePatch.old patch))
local notation "removed_" => EqualityIndex.interior prev_

variable {u : Mem} {items : Point→ℕ} {fee : ℕ}
local notation "pick_" => markerReader g ids (Spine.address b.point c) (Spine.address b.point e)
local notation "batch_" => Difference.Batch pick_ d v inner_ image (originalId I addr) u items fee
local notation "geo_" => WindowGeometry (I:=I) (d:=d) (p:=p) (L:=L) patch
local notation "pub_" => publicAfter I addr items
local notation "change_" => finiteTags (J) \ finiteTags I

local notation "idOf" => Difference.names pub_
local notation "goneRows" => Difference.records idOf (Difference.changedPoints removed_ inner_)
local notation "bornRows" => Difference.records idOf (Difference.changedPoints inner_ removed_)

local notation "heads_" => Difference.prepare g ids (Spine.address b.point c) (Spine.address b.point e)
  (inward view false c.point) (inward view true e.point) (crossReturn t u) (List.map items inner_)

variable {nextTab : CandidateTable ((I.replace d p L).side d).toFinset}
  {rv' : Opposite (K:=K) nextTab after_.bands} {csp volume saved : ℕ}
local notation "selOld" => Sites.selected whole ∪ Finset.image PointCertificate.origin (Opposite.selections rv)
local notation "selNew" => Sites.selected after_ ∪ Finset.image PointCertificate.origin (Opposite.selections rv')

local notation "nextSrc" => fun g => SharedHandle.Creation.cells g (post.chain false) (post.chain true)
variable {result : CallResult (Difference.State d)} {loc : LocatorTable}
  {es' : List Item} {dest : Tagged→ℕ} {now : Ray→Option RayRow} {newAtlas : Atlas (I.replace d p L) (fun g => SharedHandle.Creation.cells g (post.chain false) (post.chain true))}

local notation "returned_" => Difference.Returned post v patch rv rv' g ids view image room dir addr
  u items fee csp result loc es' dest now newAtlas

open ReverseJobs
variable {k : Cut} {links : Links.Store} {cache : Spine.Cache} {zs : Tape}
local notation "win_" => Spine.Window a.point b.point c.point e.point (inward view false c.point) (inward view true e.point) k
local notation "data_" => fun q => CrossingFields.ofProposal d (image q)
local notation "rows_" => Spine.dataRows items data_ inner_

theorem WindowGeometry.new_recorded (x : geo_) (legal : LegalReplace I d p L)
    (gp : GeneralPosition (J).points) (ex : exclusive (J)) : Recorded (J) after_ := by
  intro z m
  have range : z.point.1∈Set.Icc first.point.1 last.point.1 := by
    rcases List.mem_cons.mp m with h|hr
    · subst first;exact ⟨le_rfl,after_.order⟩
    · have h := after_.record_range _ hr
      exact ⟨h.1.le,h.2⟩
  rw [x.sameLow,x.sameHigh] at range
  obtain ⟨one,two⟩ := x.dom _ range
  refine Finset.mem_filter.mpr ⟨(finite_member legal.result gp ex d (z:=finiteTag z.point) rfl).mpr ?_,rfl⟩
  rw [fixedSide]
  exact ⟨((upperHull_iff_graph_or_ray z.point).mp z.front).resolve_right (fun ray => ray.2.1 one),
    ((upperHull_iff_graph_or_ray z.point).mp ((front_unchanged x.cuts z.inner).mp z.facing)).resolve_right
      (fun ray => ray.2.1 two)⟩

theorem recorded_crossing {U W : Finset Point} {table : CandidateTable U} {x y : SiteEnd U W G}
    {w : Sites table x y} (events : Recorded I w) (q) (m : q∈crossingPoints w) :
    finiteTag q∈finiteTags I := by
  obtain ⟨z,mz,hz⟩ := List.mem_filterMap.mp m
  cases z with
  | selected => simp [ownerKey,crossingOf] at hz
  | equality f =>
    obtain rfl : f.point=q := by simpa [ownerKey,crossingOf] using hz
    exact events _ mz

theorem Difference.Returned.markers (back : returned_) (events : Recorded I whole)
    (fresh : Recorded (J) after_) (phase : PhaseStream patch arr work)
    (win : win_) (wide : c.point.1<e.point.1)
    (cv : Spine.Cover after_ rv' k.after) (valid : Links.Valid links k.after)
    (initial : Spine.Labelled whole ids (publicAt addr)) :
    let out := Spine.register links u.heap ids k.fresh ((inner_).map items)
    Spine.Labelled after_ out.ret (publicAt dest) ∧ out.time≤26*k.fresh.length+27 := by
  have keep : ∀q∈crossingPoints whole,(pub_ q).addr=(publicAt addr q).addr := by
    intro q m
    simp [publicAfter,recorded_crossing events _ m]
  have rows (q) (m : q∈inner_) : Column u.heap ((pub_ q).addr,q.1) := by
    have x := (back.batch.data q m).column
    rw [back.batch.agree q m] at x
    exact x
  have same : (inner_).map items=Spine.handles pub_ inner_ := List.map_congr_left back.batch.agree
  rw [same]
  obtain ⟨out,paid⟩ := Spine.register_edited phase win wide cv valid initial keep rows
  refine ⟨?_,paid⟩
  intro q m
  exact (out q m).trans (back.event (finiteTag q) (recorded_crossing fresh q m))

end DCH.Merger.Physical.PaperReplace
