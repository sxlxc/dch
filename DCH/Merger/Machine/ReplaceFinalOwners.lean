module

public import DCH.Merger.Machine.ReplaceAllOwners

/-! The retained owner cells are disjoint from the new directory and ready to be queued again. -/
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

theorem RecordTrace.Valid.owner_cell (run : traced_) (fresh : issues_) (input : input_)
    {key} (reg : registered (J) d key) (g : Bool) :
    private_ (reslot_ g key) ∧ read tr.cross.heap (reslot_ g key) 0=some .nil := by
  rcases fresh.origin g reg with ⟨ok,id⟩|⟨q,mq,no,_,id⟩
  · rw [id]
    refine ⟨fresh.old _ (input.all _ ok g),allocated_read run.resolve.alloc ?_⟩
    cases key with
    | inl q => exact input.index.idle (.inl q) ok
    | inr q => exact (input.index.active (finiteTag q) ok).clear g
  · rw [id]
    exact ⟨(fresh.fresh _ mq _ (.inr ⟨no,g,rfl⟩)).2,(run.resolve.data _ mq).active.clear g⟩

theorem FinalRows.owner (fin : finished_) (fresh : issues_) (input : input_)
    {key} (reg : registered (J) d key) (g : Bool) :
    saved_ (reslot_ g key) ∧ (reslot_ g key)∉start::retainedIds ∧ read h (reslot_ g key) 0=some .nil := by
  obtain ⟨safe,clear⟩ := fin.run.owner_cell fresh input reg g
  have away := not_or.mp (List.mem_cons.not.mp ((fin.run.owner_layout fresh input).off key reg g))
  obtain ⟨saved,off⟩ := fin.framed (Retained.read_live clear) safe away.2
  have rd : read tr.fed.heap (reslot_ g key) 0=some .nil :=
    (fin.run.feed.2.1 _ _ (.inr (by decide))).trans clear
  exact ⟨saved,List.mem_cons.not.mpr (not_or.mpr ⟨away.1,off⟩),
    fin.copy safe away.2 rd (by decide) (by decide) (by decide)⟩

theorem FinalRows.owner_layout (fin : finished_) (fresh : issues_) (input : input_) : allAfter :=
  ⟨fun _ reg g => (fin.owner fresh input reg g).2.1,(fin.run.owner_layout fresh input).unique⟩

theorem RecordTrace.Valid.cross_active (run : traced_) (fresh : issues_) (input : input_)
    {q} (m : finiteTag q∈finiteTags (J)) : (trOwners q).Active tr.cross.heap := by
  by_cases old : finiteTag q∈finiteTags I
  · rw [publishedPairs,ite_eq_left old]
    exact (input.index.active _ old).allocated run.resolve.alloc
  · rw [publishedPairs,ite_eq_right old]
    exact (run.resolve.data _ (fresh.births q m old)).active

theorem FinalRows.private_links (fin : finished_) (fresh : issues_) (input : input_)
    {q} (m : finiteTag q∈finiteTags (J)) : read h (trOwners q).first 3=some (.ptr (trOwners q).second) := by
  have rd := (fin.run.cross_active fresh input m).stored.second
  have prior := (fin.run.owner_layout fresh input).off (.inr q) m false
  have safe := (fin.run.owner_cell fresh input (key:=.inr q) m false).1
  have held : read tr.fed.heap (trOwners q).first 3=some (.ptr (trOwners q).second) :=
    (fin.run.feed.2.1 _ _ (.inr (by decide))).trans rd
  exact fin.copy safe (fun hit => prior (.tail _ hit)) held (by decide) (by decide) (by decide)

end DCH.Merger.Physical.PaperReplace
