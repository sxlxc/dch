module

public import DCH.Merger.Machine.ReplaceRetireMatch

/-! Match the private row proof to the exact cabinet stored and returned to the caller. -/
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

structure Target (tr : RecordTrace (I:=I) (d:=d) (p:=p) (L:=L) patch)
    (post : SplicePost was t I d p L root l r A B es xs slots)
    (h : Storage) (dir start : ℕ) (room : Point→Bool→ℕ) (selected : Point→ℕ) (owners : Point→OwnerPair)
    (out : Cabinet (I.replace d p L) d X) : Prop where
  valid : out.Valid
  heap : out.image.heap=h
  root : out.image.root=root
  l : out.image.l=l
  r : out.image.r=r
  dir : out.image.dir=dir
  room : out.image.room=room
  left : out.image.A=post.chain false
  right : out.image.B=post.chain true
  names : ∀q∈(I.replace d p L).points,locate out.image.es q=post.loc q
  entry : out.start=start
  guards : out.selected=selected
  all : out.arc.owners=publishedPairs I owners tr.items
  outside : out.arc.faces=tr.plan.nextFaces

local notation "target" => Target tr post h dir start room selected owners out

theorem Target.rows (end_ : target) (fin : finished_) :
    out.arc.rows.map SiteRow.addr=batch.retained.map SiteRow.addr := by
  have line := end_.valid.shelled.stationed.ported.tapes.base.main.housed.marked.resident.directory
  have one := line.initial
  have two := line.links
  rw [end_.heap,end_.entry] at one
  rw [end_.heap] at two
  have next_ := fin.forward.resident.directory
  exact addresses_eq two next_.links (Option.some.inj (one.symm.trans next_.initial))

theorem Target.length (end_ : target) (fin : finished_) :
    out.arc.rows.length+patch.old.localPart.live.records.length=
      priorRows.length+patch.window.live.records.length := by
  have size := congrArg List.length (end_.rows fin)
  rw [List.length_map,List.length_map,PreparedWindow.retained,List.length_append,List.length_append,
    batch.image.length_eq] at size
  rw [fin.job.parts,List.length_append,List.length_append,batch.w.changed.length_eq]
  omega

theorem Target.release (end_ : target) (fin : finished_) (gp : GeneralPosition (J).points)
    (ex : exclusive (J)) {i} (away : scrap i) : Retirable out i := by
  have resident := end_.valid.shelled.stationed.ported.tapes.base.main.housed
  have any_ : ∃at_,BridgeImage out.image.heap (J) out.image.root out.image.l out.image.r out.image.A
      out.image.B out.image.es out.image.room out.image.dir out.image.addr out.image.rays at_ :=
    ⟨out.image.atlas,resident.links⟩
  rw [end_.heap,end_.root,end_.l,end_.r,end_.left,end_.right,end_.room,end_.dir] at any_
  obtain ⟨_,pub⟩ := any_
  have finite (q) (m : q∈finiteTags (J)) : dest q=out.image.addr q :=
    (fin.event_names _ m).symm.trans (by rw [←end_.all];exact resident.registry.located _ m)
  have eq (q) (m : q∈(J).points) : locate es' q=locate out.image.es q :=
    (fin.agree _ m).trans (end_.names _ m).symm
  unfold Retirable
  rw [end_.heap,end_.root,end_.l,end_.r,end_.left,end_.right,end_.room,end_.dir,end_.entry,
    end_.guards,end_.all,end_.outside]
  exact ⟨move_row fin.bridge pub eq finite gp ex away.1,
    ⟨by rw [end_.rows fin];exact away.2.sites,away.2.guard,away.2.face⟩⟩

end Reclaim

end DCH.Merger.Physical.PaperReplace
