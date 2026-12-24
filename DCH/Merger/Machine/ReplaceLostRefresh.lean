module

public import DCH.Merger.Machine.ReplaceLostFields
import Mathlib.Tactic

/-! Update both sets of saved contacts from the crossing replies and the tapes used by the interval splice. -/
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

open ReverseJobs
variable {stored : Spine.EdgeFields} {regs : Spine.LostTables}

variable {cache : Spine.Cache} {zs : Tape}

def refreshCache (g links : Links.Store) (cache : Spine.Cache) (v u : Mem) (d : Bool)
    (requests : List Shells) (answers : List EqualityIndex.Reply)
    (spent fresh front back : Tape) : TimeM ℕ (Option Spine.Cache) := do
  TimeM.tick 4
  let some pairs ← saveEdges v u d requests answers links cache.edges fresh | return none
  let regs ← Spine.refreshSlots d g links cache.edges pairs cache.regs spent front back
  return some ⟨pairs,regs⟩

theorem RecordTrace.Valid.requests (emit : Emission patch d selected owners faces image route src)
    (wrote : tr.Wrote image t res) : src.direct.ret=inputs_ := by
  obtain ⟨rfl,_⟩ := wrote
  obtain ⟨array,cost,phase,rfl⟩ := emit
  exact (direct_requests (guardOf d selected owners) (publicEvent owners) faces tr.edges phase route).1

theorem RecordTrace.Valid.refreshed (run : traced_) (entry : BridgeEntry post prior v room)
    (gp : GeneralPosition (J).points) (ex : exclusive (J))
    (fr : FringeInput part rv view lo hi T)
    (bracket : patch.low.point.1<lo.1 ∧ hi.1<patch.high.point.1)
    (phase : PhaseStream patch arr work) (reached : patch.old.Reached lo hi)
    (win : Spine.Window a.point b.point c.point e.point
      (inward view false c.point) (inward view true e.point) k)
    (cv : Spine.Cover after_ rv' k.after) (valid : Links.Valid links k.after)
    (initial : Spine.Cached d g cache whole rv)
    (vg : Links.Valid g k.before)
    (before : Spine.Cover whole rv k.before)
    (split : k.fresh.Perm (patch.window.live.slots++zs.map ReversePatch.ready))
    (subset : zs.map ReversePatch.ready⊆ReversePatch.held rv')
    (once : ∀a : Spine.EdgeFields,
      Spine.BothEdges S T last.point (crossingPoints after_) a →
      Spine.Unique ((ReversePatch.held rv').flatMap (Spine.hits links a.moving)) ∧
      Spine.Unique (after_.slots.flatMap (Spine.hits links a.fixed))) :
    let out := refreshCache g links cache v tr.cross d inputs_ replies_ k.old k.fresh
      (Spine.rows patch.window.live).ret (ReversePatch.packet zs).ret
    ∃now,out.ret=some now ∧ Spine.Cached d links now after_ rv' ∧
      out.time≤190*k.old.length+125*k.fresh.length+52*(inner_).length+74 := by
  obtain ⟨pairs,found,both,moving,fixed,cost⟩ := run.edge_fields entry gp ex fr bracket phase
    win cv valid initial.paired
  obtain ⟨result,charge⟩ := initial.stored.refresh fr phase reached win before cv vg valid
    split subset (once _ both) moving fixed
  simp only [refreshCache,TimeM.time_bind,TimeM.ret_bind,TimeM.time_tick,TimeM.ret_pure,
    TimeM.time_pure,found,(Spine.rows_read _).1,(ReversePatch.prepare _).1]
  exact ⟨_,rfl,⟨both,result⟩,by omega⟩

end DCH.Merger.Physical.PaperReplace
