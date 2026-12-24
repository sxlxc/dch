module

public import DCH.Merger.Machine.ReplaceFaceSnapshot

/-! The cross-section snapshots are disjoint from queued guards. All four fields needed for future repairs survive the final commit. -/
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

theorem RecordTrace.Valid.idle_targets (run : traced_) (fresh : issues_) (input : input_)
    (legal : LegalReplace I d p L) (gp : GeneralPosition (J).points) (ex : exclusive (J))
    {i} (mem : i∈targets_) : read tr.cross.heap i 0=some .nil := by
  obtain ⟨z,mz,rfl⟩ := WindowPlan.target_member mem
  have key : registered (J) d (ownerKey z) := by
    cases z with
    | selected c =>
      change c.origin∈((J).side (!d)).toFinset
      rw [fixedSide]
      exact upperVertices_subset _ c.rays.vertex
    | equality g => exact tr.plan.toWindowGeometry.new_guard legal gp ex mz
  rw [run.ids]
  exact (run.owner_cell fresh input key d).2

theorem FinalRows.face (fin : finished_) (fresh : issues_) (input : input_) (reg : reg_)
    (sites : EqualityIndex.Stream v.heap priorRows) (legal : LegalReplace I d p L)
    (gone : p∉(J).points) (gp : GeneralPosition (J).points) (ex : exclusive (J))
    {q} (m : finiteTag q∈finiteTags (J)) :
    (trFaces q).Stored h ∧ saved_ (trFaces q).addr ∧
    ∀z∈(trFaces q).edge,z.1∈cells d (post.chain false) (post.chain true) ∧
      z.2∈cells d (post.chain false) (post.chain true) := by
  obtain ⟨held,safe,apart,sources⟩ := fin.run.before_face fresh input reg sites legal gone gp ex m
  obtain ⟨num,pos,top,den⟩ := held.column
  have off : (trFaces q).addr∉targets_ := by
    intro hit
    have impossible := Option.some.inj (top.symm.trans (fin.run.idle_targets fresh input legal gp ex hit))
    contradiction
  have cp (f : Fin F) (w) (rd : read tr.cross.heap (trFaces q).addr f=some w)
      (one : f≠1) (four : f≠4) (eight : f≠8) :=
    fin.copy safe apart ((fin.run.feed.2.1 _ f (.inl off)).trans rd) one four eight
  refine ⟨⟨⟨num,pos,cp 0 _ top (by decide) (by decide) (by decide),
    cp 7 _ den (by decide) (by decide) (by decide)⟩,?_⟩,
    (fin.framed (Retained.read_live top) safe apart).1,?_⟩
  · intro g
    exact cp _ _ (held.shells g) (by cases g <;> decide) (by cases g <;> decide) (by cases g <;> decide)
  · have eq : cells d (post.chain false) (post.chain true)=post.chain d := by cases d <;> rfl
    rw [eq]
    exact sources

end DCH.Merger.Physical.PaperReplace
