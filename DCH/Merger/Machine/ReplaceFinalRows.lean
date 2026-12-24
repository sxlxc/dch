module

public import DCH.Merger.Machine.ReplaceBeforeRows
public import DCH.Merger.Machine.ReplaceOppositeField

/-! Join the site publication, bridge addresses and private address proofs on the actual heap handed to the caller. -/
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

structure FinalRows (tr : RecordTrace (I:=I) (d:=d) (p:=p) (L:=L) patch)
    (post : SplicePost was t I d p L root l r A B es xs slots)
    (v : Mem) (start : ℕ) (priorRows : List SiteRow) (selected : Point→ℕ) (owners : Point→OwnerPair)
    (faces : Point→EndRow) (room : Point→Bool→ℕ) (dir : ℕ) (addr : Tagged→ℕ) (h : Storage)
    (batch : PreparedWindow (I:=I) (d:=d) (p:=p) (L:=L) patch z)
    (k : Mem) (lost born : List Row) (es' : List Item) (dest : Tagged→ℕ) (now : Ray→Option RayRow)
    (next : Atlas (J) (fun g => cells g (post.chain false) (post.chain true))) : Prop where
  run : tr.Valid post v start priorRows selected owners faces room dir addr h
  job : tr.plan.Assembled tr.fed priorRows batch
  layout : SiteLayout batch post room dir addr
  site : batch.stored h post.loc room
  bridge : BridgeImage h (J) root l r (post.chain false) (post.chain true) es' room dir dest now next
  agree : ∀q∈(J).points,locate es' q=post.loc q
  keep : ∀a∈I.eventSet,a∈(J).eventSet → dest a=addr a
  names : ∀a∈finiteTags (J),(batch.pub a.point).addr=dest a
  reserve : ∀j,post.archivePrivate room dir addr batch.pub j → j∈z.heap.keys → j∉batch.dead →
    ArchiveRow h (J) (footprint root l r (post.chain false) (post.chain true) es') room dir dest j
  pass : Committed I (J) d (withoutSites z k batch.dead) k batch.P batch.prev batch.stamps batch.pub lost born
  frame : SharedFrame post k.heap h room dir addr dest born batch.pub

local notation "finished_" => FinalRows tr post v start priorRows selected owners faces room dir addr h
  batch k lost born es' dest now next

theorem RecordTrace.Valid.final_rows (run : traced_) :
    ∃(z : Mem) (batch : PreparedWindow (I:=I) (d:=d) (p:=p) (L:=L) patch z)
      (k : Mem) (lost born : List Row) (es' : List Item) (dest : Tagged→ℕ) (now : Ray→Option RayRow)
      (next : Atlas (J) newSrc),
      FinalRows tr post v start priorRows selected owners faces room dir addr h batch k lost born es' dest now next := by
  obtain ⟨z,x,job,archive⟩ := run.result.trace
  obtain ⟨es',dest,now,next,bridge,agree,ids,names,off,k,lost,born,pass,frame⟩ := archive.addresses
  refine ⟨z,x,k,lost,born,es',dest,now,next,run,job,archive.layout,archive.site,
    bridge,agree,ids,names,?_,pass,frame⟩
  intro j safe live miss
  obtain ⟨seen,reserved,events⟩ := off _ safe live miss
  exact ⟨seen,reserved,fun q _ => safe.2.1 q,safe.2.2.1,events⟩

end DCH.Merger.Physical.PaperReplace
