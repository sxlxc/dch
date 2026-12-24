module

public import DCH.Merger.Machine.ReplaceDirectScan
public import DCH.Merger.SearchSpineLedger
import Mathlib.Tactic

/-! The reverse pass reads the forward packet buffer. Its boundary and core computations charge the column potential before the interleaved list is spliced. -/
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

theorem WindowGeometry.reverse_scan (x : geo_) (stream : PhaseStream patch arr work)
    (entry : BridgeEntry post prior v room) (gp : GeneralPosition (J).points) (ex : exclusive (J))
    (fr : FringeInput part rv view lo hi T)
    (gap : patch.low.point.1<lo.1 ∧ hi.1<patch.high.point.1)
    (second : stream.Second view rv back rv')
    (reversed : ReverseFingers.Valid aux (post.chain (!d)) faces S V G K)
    (images : ∀q∈inner_,CrossingImage post.chain (image q) q)
    (same : src=route.reframe (original image stream)) :
    ∃built time,SecondCall view c.point e.point rv.blocks access_ nextTab fetch_ back src built time ∧
      built <:+: rv'.blocks ∧ VisitedSecond stream view rv back nextTab access_ fetch_ built rv'.blocks ∧
      time+58*columnPotential S T≤466*work+58*columnPotential S V+179*view.fresh.length+85710 := by
  let encode : SiteEnd S T G → PhaseRef := ref_ image
  have supply (z : EdgeEquality S T G) :
      (fetch_).Supplies (UpperChain (discretize S K)) (encode (.equality z)) z.point := by
    by_cases inner : patch.low.point.1<z.point.1 ∧ z.point.1<patch.high.point.1
    · have range := inner
      rw [patch.lowColumn,patch.highColumn] at range
      have img := images _ (x.complete_face gp ex range)
      exact reversed.read_inside fr.rev fr.shrink z img (entry.cross_payload img.pair) inner.1 inner.2
    exact reversed.read_outside fr.edit fr.left fr.right gap z inner
  obtain ⟨blocks,cost,core,sub,visits,time⟩ := second_call (encode:=encode) (fetch:=fetch_)
    stream second fr reversed.guards supply
  subst src
  exact ⟨blocks,cost,core,sub,visits,time⟩

theorem splice_scan (stream : PhaseStream patch arr work)
    (second : SecondCall view c.point e.point rv.blocks access_ nextTab fetch_ back src built reverse)
    (visits : VisitedSecond stream view rv back nextTab access_ fetch_ built rv'.blocks)
    (live : Spine.Resident g whole rv) :
    ∃(links : Links.Store) (k : Cut) (zs : Tape) (ticks : ℕ),
      Spine.Resident links after_ rv' ∧
      Spine.Cover whole rv k.before ∧ Spine.Cover after_ rv' k.after ∧
      Spine.Window a.point b.point c.point e.point (inward view false c.point) (inward view true e.point) k ∧
      k.fresh.Perm (patch.window.live.slots++zs.map ReversePatch.ready) ∧ zs.map ReversePatch.ready⊆ReversePatch.held rv' ∧
      Spine.Ledger patch view rv back nextTab access_ fetch_ built src reverse g
        start_ stop_ k.fresh links k.old zs ticks ∧
      ticks+Spine.credit after_ rv'≤Spine.credit whole rv+48*patch.window.live.records.length+
        22368*work+8592*view.fresh.length+4114144 := by
  obtain ⟨h,cost,run,res,bill⟩ := Spine.step live visits second rfl rfl
  obtain ⟨_,_,_,_,out,_⟩ := run.release visits
  obtain ⟨cut,reverse_,before,after,window,seq,perm,sub,ledger⟩ := out.ledger visits live
  rw [←seq] at ledger
  exact ⟨h,cut,reverse_,cost,res,before,after,window,perm,sub,ledger,bill⟩

end DCH.Merger.Physical.PaperReplace
