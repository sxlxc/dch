module

public import DCH.Merger.Machine.ReplaceFinalOwners

/-! The event root and its two private owner cells remain readable on the same public heap. -/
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

theorem FinalRows.private_event (fin : finished_) {i} (safe : private_ i)
    {a} (m : a∈finiteTags (J)) : i≠dest a := by
  by_cases old_ : a∈finiteTags I
  · rw [fin.keep _ (Finset.mem_filter.mp old_).1 (Finset.mem_filter.mp m).1]
    exact safe.2.2.2.1 a (Finset.mem_filter.mp old_).1
  · rw [←fin.names _ m]
    rw [←fin.job.parent] at safe
    exact safe.2.2.2.2 _ (Finset.mem_sdiff.mpr ⟨m,old_⟩)

theorem FinalRows.root_link (fin : finished_) (fresh : issues_) (input : input_)
    {q} (m : finiteTag q∈finiteTags (J)) :
    read h (trOwners q).publicId 8=some (.ptr (trOwners q).first) := by
  have atCross_ := (fin.run.cross_active fresh input m).stored.root
  have throughFeed : read tr.fed.heap (trOwners q).publicId 8=some (.ptr (trOwners q).first) :=
    (fin.run.feed.2.1 _ _ (.inr (by decide))).trans atCross_
  have off : (trOwners q).publicId∉batch.dead := by
    intro hit
    obtain ⟨row,mr,id⟩ := List.mem_map.mp (fin.in_old hit)
    exact fin.private_event (fin.run.layout.prior _ mr) m (id.trans (fin.event_names _ m))
  have unstamped : (trOwners q).publicId∉batch.stamps.map Prod.snd := by
    intro hit
    have target : (trOwners q).publicId∈targets_ := by
      rw [target_names,←fin.job.parent]
      rwa [batch.owners] at hit
    exact fin.private_event (fin.run.layout.guards target).1 m (fin.event_names _ m)
  have printed := (drop_read z.heap 8 off).trans (allocated_read fin.job.allocation throughFeed)
  have ready := (fin.pass.writes.frame _ 8 (.inr (.inr (by decide))) (.inr (by decide))
    (.inl unstamped) (.inr (by decide))).trans printed
  have name : (trOwners q).publicId=dest (finiteTag q) := fin.event_names _ m
  rw [name] at ready ⊢
  exact fin.frame.rootLink _ m _ ready

theorem FinalRows.active_pairs (fin : finished_) (fresh : issues_) (input : input_) :
    ∀a∈finiteTags (J),(trOwners a.point).Active h := by
  intro a ma
  have m : finiteTag a.point∈finiteTags (J) := (finite_as_tag ma).symm ▸ ma
  have slot := fin.owner fresh input (key:=.inr a.point) m
  exact ⟨⟨fin.root_link fresh input m,fin.private_links fresh input m,(slot true).1.live,
    (fin.run.cross_active fresh input m).stored.distinct⟩,fun g => (slot g).2.2⟩

end DCH.Merger.Physical.PaperReplace
