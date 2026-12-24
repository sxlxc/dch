module

public import DCH.Merger.Machine.ReplaceCapacity

/-! Return the cleaned heap and updated fields after consuming all queued releases. Both processing passes are charged to the old and new certificate windows. -/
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

variable {index : FieldsAt} {X : Finset Point} {out : Cabinet (I.replace d p L) d X}
local notation "queue_" => releases index lost issued_

local notation "target" => Target tr post h dir start room selected owners out
local notation "priorN" => List.length (Sites.records patch.old.localPart.live)
local notation "writtenN" => List.length (Sites.records patch.window.live)
local notation "bornN" => Finset.card (finiteTags J \ finiteTags I)

def clean (h : Storage) (index : FieldsAt) (lost : List Row) (issued : List Bundle) :
    TimeM ℕ (Storage × FieldsAt) := do
  let log ← prepare index lost issued
  let finalHeap ← drain h log.2
  pure (finalHeap,log.1)

variable {issued : List Bundle}

theorem clean_spec (h : Storage) (index : FieldsAt) (lost : List Row) (issued : List Bundle) :
    (clean h index lost issued).ret=(eraseAll h (releases index lost issued),(prepare index lost issued).ret.1) ∧
    (clean h index lost issued).time=39*lost.length+44*issued.length+4*(releases index lost issued).length+4 := by
  simp only [clean,TimeM.ret_bind,TimeM.ret_pure,TimeM.time_bind,TimeM.time_pure,
    (prepare_spec ..).1,(prepare_spec ..).2,(drain_spec ..).1,(drain_spec ..).2]
  exact ⟨trivial,by omega⟩

theorem lost_limit (fin : finished_) (rev : revision) (ok : I.Legal) (legal : LegalReplace I d p L)
    (gp : GeneralPosition I.points) (gp' : GeneralPosition (J).points)
    (ex : exclusive I) (ex' : exclusive (J)) : lost.length≤priorN := by
  let x := tr.plan.toWindowGeometry
  have eq := (patch_tags ok legal gp gp' ex ex' x.edit x.low x.high patch x.sameLow x.sameHigh
      x.width x.lo x.hi x.cutsOld x.cuts x.dom).1
  rw [(label_streams fin).lengths.1,rev.lost_length,←eq]
  refine (Finset.card_le_card Finset.sdiff_subset).trans ((List.toFinset_card_le _).trans ?_)
  rw [List.length_map]
  exact List.length_filterMap_le ..

theorem clean_bound (fin : finished_) (rev : revision) (fields : Indexed I owners faces index)
    (ok : I.Legal) (legal : LegalReplace I d p L)
    (gp : GeneralPosition I.points) (gp' : GeneralPosition (J).points)
    (ex : exclusive I) (ex' : exclusive (J)) :
    (clean h index lost issued_).time≤51*priorN+48*writtenN+4 := by
  have labels := label_streams fin
  have count := rev.count fields labels
  have le := lost_limit fin rev ok legal gp gp' ex ex'
  have sz : (emitted_).length≤writtenN := interior_le _
  have same := labels.lengths.1
  rw [(clean_spec ..).2,labels.lengths.2]
  omega

end Reclaim

end DCH.Merger.Physical.PaperReplace
