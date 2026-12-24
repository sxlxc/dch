module

public import DCH.Merger.Machine.ReplaceDeltaHeads
import Mathlib.Tactic

/-! Execute ray recovery, FindBridge, and the ordered report on the callback heap with the two locally derived queue heads. -/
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

variable {P : Set ℕ}
local notation "beforeMarks" => Marks v.heap P (publicEvent owners) (whole.records.map ownerKey) priorRows
local notation "idOf" => Difference.names trPublic
local notation "goneRows" => Difference.records idOf (Difference.changedPoints removed_ inner_)
local notation "bornRows" => Difference.records idOf (Difference.changedPoints inner_ removed_)

local notation "heads_" => Difference.heads g ids (Spine.address b.point c) (Spine.address b.point e)
  (inward view false c.point) (inward view true e.point) (crossReturn t (RecordTrace.cross tr)) replies_

def Difference.program (d : Bool) := appendRepairs d (Routine.skip Width F)

abbrev Difference.State (d : Bool) := (wideInterface (Difference.program d)).machine.State

variable {nextTab : CandidateTable ((I.replace d p L).side d).toFinset}
  {rv' : Opposite (K:=K) nextTab after_.bands} {csp volume saved : ℕ}
local notation "selOld" => Sites.selected whole ∪ Finset.image PointCertificate.origin (Opposite.selections rv)
local notation "selNew" => Sites.selected after_ ∪ Finset.image PointCertificate.origin (Opposite.selections rv')

theorem RecordTrace.Valid.direct_return (run : traced_) (entry : BridgeEntry post prior v room)
    (base : before_) (legal : LegalReplace I d p L)
    (gp : GeneralPosition I.points) (gp' : GeneralPosition (J).points)
    (ex : exclusive I) (ex' : exclusive (J))
    (packet : PublicBases I xs dir addr)
    (index : GuardRegistry post v room dir addr start priorRows selected owners)
    (events : Recorded I whole) (oldMarks : beforeMarks)
    (fr : FringeInput part rv view lo hi T) (shown : view.old∈upperVertices (S∪V : Finset Point))
    (held : Spine.Resident g whole rv) (seen : Spine.Labelled whole ids (publicEvent owners))
    (phase : PhaseStream patch arr work) (reached : patch.old.Reached lo hi)
    (bracket : patch.low.point.1<lo.1 ∧ hi.1<patch.high.point.1)
    (gone : p∉(J).points)
    (marks : CutMarks was v.heap A B p (atlas.data p) prior room)
    (bill : PatchBudget (I:=I) (d:=d) (p:=p) (L:=L) patch rv rv' volume saved csp) :
    let call := heads_
    ∃(result : CallResult (Difference.State d)) (loc : LocatorTable),
      PublicReturn post room dir addr (Difference.program d) (wideStart call.ret) result loc ∧
      (∃input : entry.MarkedDelta call.ret dir addr old goneRows bornRows,input.Returned result.state.heap) ∧
      result.time+repairPotential (J) (selNew) csp≤repairPotential I (selOld) csp+
        repairConstant csp*(1+L.length+result.output.length) ∧
      result.peak≤tr.cross.size+4+result.output.length ∧
      result.state.heap.keys.card+I.eventSet.card+5+(bankIds post.bank).length+(bornRows).length=
        tr.cross.size+(J).eventSet.card ∧ call.time≤223*(inner_).length+854 := by
  obtain ⟨input,fing,keys,time⟩ := run.direct_heads entry base legal gp gp' ex ex' packet index events
    oldMarks fr shown held seen phase reached bracket
  obtain ⟨ans,loc,exec,renewed,back,valid,readable,points,report,stable,bases,cost,peak,space⟩ :=
    input.return_call base legal gone gp gp' ex ex' packet marks fing _ _ bill.selections csp
      (fun _ => .nil) (fun _ => .nil) _ _ (Routine.skip_runs _)
  have size : (heads_).ret.size=tr.cross.size := congrArg Finset.card keys
  rw [size] at space
  rw [Nat.zero_add] at cost
  refine ⟨ans,loc,⟨exec,renewed,valid,readable,points,report,stable,bases⟩,
    ⟨input,back⟩,cost,?_,space,time⟩
  change ans.peak≤max (heads_).ret.size ((heads_).ret.size+4+ans.output.length) at peak
  omega

end DCH.Merger.Physical.PaperReplace
