module

public import DCH.Merger.Machine.ReplaceMarkerRead
public import DCH.Merger.SearchSpineRelabel
public import DCH.Merger.Machine.ReplaceEntryImage
import Mathlib.Tactic

/-! Transfer the public handles in callback order. Only the
registered portion of the new station tape and the actual reply
queue are traversed. -/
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

variable {k : Cut} {left right : Bool}
  {array : ColumnArray (UpperChain (discretize ((I.replace d p L).side d).toFinset G))}
  {work : ℕ} {nextTab : CandidateTable ((I.replace d p L).side d).toFinset}
  {rv' : Opposite (K:=K) nextTab after_.bands}

/-- Read each reply's public pointer and link it into the input to
the installation pass. Include the scratch cells in the charge. -/
def replyIds : List EqualityIndex.Reply → TimeM ℕ (List ℕ)
  | [] => do TimeM.tick 1; pure []
  | b::rest => do
    TimeM.tick 6
    let ids ← replyIds rest
    pure (b.1.publicId::ids)

theorem reply_ids (rs : List EqualityIndex.Reply) :
    (replyIds rs).ret=rs.map (fun r => r.1.publicId) ∧ (replyIds rs).time=6*rs.length+1 := by
  induction rs with
  | nil => exact ⟨rfl,rfl⟩
  | cons b rs ih =>
    simp only [replyIds,TimeM.ret_bind,TimeM.time_bind,TimeM.time_tick,TimeM.time_pure,
      TimeM.ret_pure,List.map_cons,List.length_cons,ih.1,ih.2]
    exact ⟨trivial,by omega⟩

def registerReplies (g : Links.Store) (heap : Storage) (ids : Spine.Markers) (xs : ReversePatch.Tape)
    (rs : List EqualityIndex.Reply) := do
  let refs ← replyIds rs
  Spine.register g heap ids xs refs

theorem RecordTrace.Valid.bindings (run : traced_) (q : Point) (mem : q∈inner_) :
    (tr.items q).owners=trOwners q := by
  unfold publishedPairs
  split
  next old_ =>
    exact (run.resolve.data q mem).same _ (by simp [knownOwners,old_])
  rfl

theorem RecordTrace.Valid.installed (run : traced_)
    (events : Recorded I whole) (phase : PhaseStream patch array work)
    (win : Spine.Window a.point b.point c.point e.point left right k) (wide : c.point.1<e.point.1)
    (cv : Spine.Cover after_ rv' k.after) (valid : Links.Valid g k.after)
    (initial : Spine.Labelled whole ids (publicEvent owners)) :
    let out := registerReplies g tr.cross.heap ids k.fresh replies_
    Spine.Labelled after_ out.ret trPublic ∧
      out.time≤26*k.fresh.length+6*(inner_).length+28 := by
  have keep : ∀q∈crossingPoints whole,(trPublic q).addr=(publicEvent owners q).addr := by
    intro q m
    obtain ⟨z,mz,hz⟩ := List.mem_filterMap.mp m
    cases z with
    | selected => simp [ownerKey,crossingOf] at hz
    | equality f =>
      obtain rfl : f.point=q := by simpa [ownerKey,crossingOf] using hz
      simp [publicEvent,publishedPairs,events _ mz]
  have rows (q) (m : q∈inner_) : Column tr.cross.heap ((trPublic q).addr,q.1) := by
    have x := (run.resolve.data q m).column
    rw [run.bindings q m] at x
    exact x
  obtain ⟨out,paid⟩ := Spine.register_edited phase win wide cv valid initial keep rows
  obtain ⟨seq,elapsed⟩ := reply_ids replies_
  have same : (replyIds replies_).ret=Spine.handles trPublic inner_ := by
    rw [seq,List.map_map]
    apply List.map_congr_left
    intro q m
    exact congrArg OwnerPair.publicId (run.bindings q m)
  rw [List.length_map] at elapsed
  simp only [registerReplies,TimeM.ret_bind,TimeM.time_bind,same,elapsed]
  exact ⟨out,by omega⟩

end DCH.Merger.Physical.PaperReplace
