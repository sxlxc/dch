module

public import DCH.Merger.Machine.ReplaceLostRefresh
import Mathlib.Tactic

/-! Read, allocate, register and publish. Both walks consume
the replies of this execution, and the writer starts with its heap. -/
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

variable {k : Cut} {left right : Bool}
  {nextTab : CandidateTable ((I.replace d p L).side d).toFinset}
  {rv' : Opposite (K:=K) nextTab after_.bands} {links : Links.Store}


variable {cache : Spine.Cache} {zs : Tape}

/-- The output time and peak here are those of the writer alone.
The caller adds `ticks` for all the work leading up to it. -/
def MarkerPass (g links : Links.Store) (ids : Spine.Markers) (ll rr : Links.Ref)
    (src : SourceStream) (outside : Router) (fresh : Tape) (side : Bool) (t v : Mem)
    (next : Spine.Markers) (writer : CallResult (StreamState side)) (ticks : ℕ)
    (cache updated : Spine.Cache) (spent front back : Tape) (extra : ℕ) :=
  ∃u replies cost,
    ReadCrossings g ids ll rr src side v u replies cost ∧
    let saved := refreshCache g links cache v u side src.direct.ret replies spent fresh front back
    saved.ret=some updated ∧ extra=saved.time ∧
    let fingers := registerReplies links u.heap ids fresh replies
    let args := directBatch (outside.attach src) side replies
    ∃batch,args.ret=some batch ∧ next=fingers.ret ∧
      writeBatch batch (crossReturn t u) side writer ∧ ticks=cost+fingers.time+args.time+6

def WriterFits {σ : Type} (finish res : CallResult σ) :=
  finish.state=res.state ∧ finish.output=res.output ∧ finish.time≤res.time ∧ finish.peak≤res.peak

theorem RecordTrace.Valid.publish (run : traced_) (ok : I.Legal)
    (legal : LegalReplace I d p L) (gp : GeneralPosition I.points)
    (gp' : GeneralPosition (J).points) (ex : exclusive I) (ex' : exclusive (J))
    (fr : FringeInput part rv view lo hi T) (shown : view.old∈upperVertices (S∪V : Finset Point))
    (held : Spine.Resident g whole rv) (seen : Spine.Labelled whole ids (publicEvent owners))
    (emitted : Emission patch d selected owners faces image route src)
    (wrote : tr.Wrote image t res) (events : Recorded I whole)
    (phase : PhaseStream patch arr work) (restored : outer.attach src=original image phase)
    (win : Spine.Window a.point b.point c.point e.point (inward view false c.point) (inward view true e.point) k)
    (wide : c.point.1<e.point.1)
    (cv : Spine.Cover after_ rv' k.after) (valid : Links.Valid links k.after)
    (entry : BridgeEntry post prior v room)
    (bracket : patch.low.point.1<lo.1 ∧ hi.1<patch.high.point.1)
    (reached : patch.old.Reached lo hi)
    (initial : Spine.Cached d g cache whole rv)
    (vg : Links.Valid g k.before)
    (before : Spine.Cover whole rv k.before)
    (split : k.fresh.Perm (patch.window.live.slots++zs.map ReversePatch.ready))
    (subset : zs.map ReversePatch.ready⊆ReversePatch.held rv')
    (once : ∀a : Spine.EdgeFields,
      Spine.BothEdges S T last.point (crossingPoints after_) a →
      Spine.Unique ((ReversePatch.held rv').flatMap (Spine.hits links a.moving)) ∧
      Spine.Unique (after_.slots.flatMap (Spine.hits links a.fixed))) :
    ∃next finish ticks updated extra,
      MarkerPass g links ids (Spine.address b.point c) (Spine.address b.point e)
        src outer k.fresh d t v next finish ticks
        cache updated k.old (Spine.rows patch.window.live).ret (ReversePatch.packet zs).ret extra ∧
      Spine.Cached d links updated after_ rv' ∧
      extra≤190*k.old.length+125*k.fresh.length+52*(inner_).length+74 ∧
      WriterFits finish res ∧ Spine.Labelled after_ next trPublic ∧
      ticks≤24*n+(stepLimit+43)*patch.window.live.records.length+26*k.fresh.length+117 := by
  obtain ⟨readTime,read_,spent,finish,sent,same,out,tm,peak⟩ :=
    run.read_crossings ok legal gp gp' ex ex' fr shown held seen emitted wrote
  obtain ⟨done,paid⟩ := run.installed events phase win wide cv valid seen
  obtain ⟨updated,stored,cache_,fee_⟩ := run.refreshed entry gp' ex' fr bracket phase reached
    win cv valid initial vg before split subset once
  rw [←RecordTrace.Valid.requests emitted wrote] at stored fee_
  rw [←wrote.1] at restored
  obtain ⟨args,fee⟩ := run.arguments ok legal gp ex phase
  rw [←restored] at args fee
  refine ⟨_,_,_,_,_,⟨tr.cross,replies_,readTime,read_,stored,rfl,_,args,rfl,sent,rfl⟩,cache_,fee_,
    ⟨same,out,tm,peak⟩,done,?_⟩
  have small := interior_le patch.window.live
  have charge := Nat.mul_le_mul_left (stepLimit+1) small
  unfold batchCost at spent
  rw [Nat.add_mul] at charge ⊢
  simp only [Nat.one_mul,Nat.add_mul] at charge spent
  omega

end DCH.Merger.Physical.PaperReplace
