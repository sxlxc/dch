module

public import DCH.Merger.Machine.ReplaceRetireCount

/-! Recover the logical points of the lost queue and label the emitted machine outputs. These labels are proof indices and incur no geometric queries. -/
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

def dropped (W : Inputs) (d : Bool) (lost : List Row) :=
  lost.map fun r => (atColumn (W.side (!d)).toFinset r.2).point

theorem drop_tags (W : Inputs) (d : Bool) (lost : List Row) :
    (dropped W d lost).map finiteTag=(labelled (W.side (!d)).toFinset lost).map Prod.snd := by
  simp only [dropped,labelled,List.map_map,Function.comp_def]
  rfl

local notation "prev_" => dropped J d lost
local notation "tagged_" => Labels owners trOwners trFaces prev_ emitted_ lost issued_

theorem drop_spec (fin : finished_) :
    (∀p,p∈prev_ ↔ finiteTag p∈finiteTags I ∧ finiteTag p∉finiteTags (J)) ∧
    (prev_).Nodup := by
  have eq := fin.pass.delta.lostLabels
  have nd := fin.pass.delta.lostOnce
  rw [←drop_tags] at eq nd
  refine ⟨?_,List.Nodup.of_map _ nd⟩
  intro q
  have mem := Finset.mem_sdiff (a:=finiteTag q) (s:=finiteTags I) (t:=finiteTags (J))
  rw [←eq,List.mem_toFinset,List.mem_map] at mem
  rw [←mem]
  exact ⟨fun m => ⟨q,m,rfl⟩,fun ⟨x,m,id⟩ => (show x=q from congrArg Tagged.point id) ▸ m⟩

theorem label_streams (fin : finished_) : tagged_ := by
  constructor
  · have prior := (drop_spec fin).1
    unfold dropped
    rw [List.map_map]
    apply List.map_congr_left
    intro r mr
    let q := (atColumn ((J).side (!d)).toFinset r.2).point
    have m : q∈prev_ := List.mem_map_of_mem (f:=fun r : Row => (atColumn ((J).side (!d)).toFinset r.2).point) mr
    have old := ((prior q).mp m).1
    have eq : r.1=(batch.pub q).addr := fin.pass.named r (List.mem_append_left _ mr)
    rw [fin.job.parent,fin.run.public_,publicEvent,publishedPairs,ite_eq_left old] at eq
    exact eq
  · apply List.map_congr_left
    intro q m
    unfold bundle Binding.out
    rw [published_at fin.run.resolve m,updated_address fin.run m]

end Reclaim

end DCH.Merger.Physical.PaperReplace
