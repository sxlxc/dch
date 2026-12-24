module

public import DCH.Merger.Machine.ReplaceRetireLabels

/-! Validate the changes against the actual finite event images. An issued event either retains the old public owner pair or uses a row fresh for the entire source heap. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace
open PointerMachine FingerTree.Code SourceSplice SharedHandle SharedHandle.Alignment SharedHandle.Creation BridgeCode TwoSource
open BridgeCode.Capture BridgeCode.RepairBatch BridgeCode.RayScan BridgeCode.CertificateDifference Overlay
open FiniteQueue (Ticket)
open CertificateEventDelta EqualityIndex Historical GuardIndex LostEquality Publish
open Cslib.Algorithms.Lean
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
local notation "newFoot" es' => footprint root l r (post.chain false) (post.chain true) es'
local notation "newSrc" => fun g => SharedHandle.Creation.cells g (post.chain false) (post.chain true)
local notation "newTag" => fun e : EdgeEquality S T G => trFaces (EdgeEquality.point e)
local notation "newLog" => logOf newTag after_
variable {z k : Mem} {batch : PreparedWindow (I:=I) (d:=d) (p:=p) (L:=L) patch z}
  {es' : List Item} {dest : Tagged→ℕ} {now : Ray→Option RayRow}
  {next : Atlas (I.replace d p L) (fun g => SharedHandle.Creation.cells g (post.chain false) (post.chain true))}
local notation "bridge_" => BridgeImage h (J) root l r (post.chain false) (post.chain true) es' room dir dest now next
local notation "private_" => SplicePost.archivePrivate post room dir addr (WindowPlan.pub (RecordTrace.plan tr))
local notation "saved_" => ArchiveRow h (J) (newFoot es') room dir dest
local notation "newP" => (fun q => room q true) '' (SetLike.coe (Inputs.points J))
local notation "finished_" => FinalRows tr post v start priorRows selected owners faces room dir addr h
  batch k lost born es' dest now next

local notation "idx_" => GuardRegistry post v room dir addr start priorRows selected owners
local notation "reg_" => FaceRegistry post v room dir addr faces G
local notation "priorIds" => List.map SiteRow.addr priorRows
local notation "retainedIds" => List.map SiteRow.addr (PreparedWindow.retained batch)
local notation "targets_" => targets (WindowPlan.owner (RecordTrace.plan tr))
  (drafts trFaces patch.window.live)
local notation "beforeRows" => ArchiveRows was I d root l r A B es prior dir addr G start priorRows selected owners faces

local notation "atInput" => knownOwners I owners
local notation "atCross" => RecordTrace.items tr
local notation "emitted_" => EqualityIndex.interior patch.window.live
local notation "changes_" => (finiteTags (I.replace d p L) \ finiteTags I)
local notation "orig_" => guardOf d selected owners
variable {arr : ColumnArray (UpperChain (discretize ((I.replace d p L).side d).toFinset G))}
  {phaseWork : ℕ}

local notation "issues_" => RecordTrace.Issues tr post v owners room dir addr
local notation "slot_" g:max key:max => guardOf g selected owners key
local notation "reslot_" g:max key:max => guardOf g selected trOwners key
local notation "allBefore" => OwnerLayout I d start priorRows selected owners
local notation "allAfter" => OwnerLayout J d start (PreparedWindow.retained batch) selected trOwners
local notation "input_" => OwnerInput post v start priorRows selected owners room dir addr

namespace Reclaim
local notation "scrap" id:max => ArchiveRow h (I.replace d p L) (newFoot es') room dir dest id ∧
    Off (I.replace d p L) d start (PreparedWindow.retained batch) selected trOwners trFaces id
local notation "tagged" inp:max q:max => finiteTag q∈finiteTags inp

local notation "issued_" => List.map (fun q => Binding.out (atCross q)) emitted_

local notation "prev_" => dropped J d lost
local notation "tagged_" => Labels owners trOwners trFaces prev_ emitted_ lost issued_
local notation "revision" => Revision I J owners faces trOwners trFaces prev_ emitted_

theorem cross_apart (fin : finished_) (rows : beforeRows) (rep : before_) (fresh : issues_) (idx : idx_)
    {p q} (current : tagged (J) p) (prev : tagged I q)
    (same : (trOwners p).publicId=(owners q).publicId) : p=q := by
  by_cases old : tagged I p
  · have id : addr (finiteTag p)=addr (finiteTag q) := by
      have eq : (owners p).publicId=(owners q).publicId := by
        simpa only [publishedPairs,old,↓reduceIte] using same
      exact (rows.located _ old).symm.trans (eq.trans (rows.located _ prev))
    exact congrArg Tagged.point (rep.events.finite.unique
      (Finset.mem_filter.mp old).1 (Finset.mem_filter.mp prev).1 id)
  have live : (owners q).publicId∈v.heap.keys := Retained.read_live (idx.active _ prev).stored.root
  have m := fresh.births p current old
  have new_ : atInput p=none := ite_eq_right old
  rw [published_at fin.run.resolve m] at same
  exact (fin.run.resolve.issued m new_ List.mem_cons_self (same.symm ▸ live)).elim

theorem window_revision (fin : finished_) (rows : beforeRows) (rep : before_) (fresh : issues_)
    (idx : idx_) (legal : LegalReplace I d p L)
    (gp : GeneralPosition (J).points) (ex : exclusive (J))
    (stream : PhaseStream patch arr phaseWork) : revision := by
  obtain ⟨previous,once⟩ := drop_spec fin
  refine ⟨?_,fun _ now _ was => cross_apart fin rows rep fresh idx now was,previous,
    fun _ m => tr.plan.toWindowGeometry.emitted legal gp ex (interior_right m),
    fun q m _ => ite_eq_left m,?_,once,interior_nodup _ stream.span⟩
  · intro x mx y my same
    have eq : dest (finiteTag x)=dest (finiteTag y) :=
      (fin.event_names _ mx).symm.trans (same.trans (fin.event_names _ my))
    exact congrArg Tagged.point (fin.bridge.events.finite.unique (Finset.mem_filter.mp mx).1
      (Finset.mem_filter.mp my).1 eq)
  · intro q m no
    refine ⟨by_contra fun absent => no (fresh.births q m absent),?_⟩
    obtain ⟨geo,dis⟩ := input_geometry (J) d gp ex
    obtain ⟨one,two⟩ := (finite_member legal.result gp ex d (z:=finiteTag q) rfl).mp (Finset.mem_filter.mp m).1
    rw [fixedSide] at geo dis one
    obtain ⟨g,id⟩ := finite_edge geo dis tr.plan.cuts one two
    change g.point=q at id
    subst q
    rw [fin.run.fresh,updatedFaces]
    exact ite_eq_right (fun inside => no (tr.plan.toWindowGeometry.complete_face gp ex (g:=g) inside))

end Reclaim

end DCH.Merger.Physical.PaperReplace
