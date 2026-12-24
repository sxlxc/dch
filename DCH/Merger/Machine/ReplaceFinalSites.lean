module

public import DCH.Merger.Machine.ReplaceFinalMarks

/-! The retained directory rows stay private and live. Only the retired sublist is released, and only the new middle is allocated. -/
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

theorem RecordTrace.Valid.fed_keys (run : traced_) : tr.fed.heap.keys=tr.cross.heap.keys :=
  run.feed.1

theorem RecordTrace.Valid.fed_live (run : traced_) {i} (live : i∈v.heap.keys) : i∈tr.fed.heap.keys := by
  rw [run.fed_keys]
  exact base_live run.resolve.alloc live

theorem FinalRows.in_old (fin : finished_) {i} (mem : i∈batch.dead) : i∈priorIds := by
  rw [fin.job.parts,List.map_append,List.map_append]
  exact List.mem_append_left _ (List.mem_append_right _ mem)

theorem FinalRows.old_live (fin : finished_) (idx : idx_) {i} (mem : i∈priorIds) :
    i∈tr.fed.heap.keys :=
  fin.run.fed_live (idx.resident (.tail _ mem))

theorem FinalRows.header (fin : finished_) : saved_ start := by
  rw [←fin.run.base,←fin.job.parent]
  exact fin.reserve _ fin.layout.header (Retained.read_live batch.prior.header)
    (fun m => (batch.old_away m).1 rfl)

theorem FinalRows.sites (fin : finished_) (idx : idx_) :
    ∀row∈batch.retained,saved_ row.addr := by
  intro row mem
  have safe := fin.layout.rows row mem _ (.inl rfl)
  refine fin.reserve _ safe ?_ ?_
  · rcases List.mem_append.mp mem with front|back
    · rcases List.mem_append.mp front with old|fresh
      · exact base_live fin.job.allocation (fin.old_live idx (List.mem_map_of_mem (f:=SiteRow.addr)
          (fin.job.parts.symm ▸ List.mem_append_left _ (List.mem_append_left _ old))))
      · exact fin.job.allocation.listed _ (List.mem_map_of_mem (f:=SiteRow.addr) fresh)
    · exact base_live fin.job.allocation (fin.old_live idx (List.mem_map_of_mem (f:=SiteRow.addr)
        (fin.job.parts.symm ▸ List.mem_append_right _ back)))
  · intro dead
    obtain ⟨_,_,left,right⟩ := batch.old_away dead
    rcases List.mem_append.mp mem with front|back
    · rcases List.mem_append.mp front with old|fresh
      · exact left (List.mem_map_of_mem old)
      · exact separate_nodes fin.job.allocation _ (List.mem_map_of_mem fresh) (fin.old_live idx (fin.in_old dead))
    · exact right (List.mem_map_of_mem back)

theorem FinalRows.framed (fin : finished_) {i} (live : i∈tr.cross.heap.keys) (safe : private_ i)
    (apart : i∉priorIds) : saved_ i ∧ i∉retainedIds := by
  have held : i∈tr.fed.heap.keys := fin.run.fed_keys.symm ▸ live
  refine ⟨fin.reserve _ (by change private_ i at safe; rw [←fin.job.parent] at safe;exact safe)
    (base_live fin.job.allocation held) (fun hit => apart (fin.in_old hit)),?_⟩
  simp only [PreparedWindow.retained,List.map_append,List.mem_append]
  rw [fin.job.parts,List.map_append,List.map_append] at apart
  simp only [List.mem_append] at apart
  exact fun hit => hit.elim (fun h => h.elim (fun m => apart (.inl (.inl m)))
    (fun m => separate_nodes fin.job.allocation i m held)) (fun m => apart (.inr m))

theorem FinalRows.copy (fin : finished_) {i f w}
    (safe : private_ i) (apart : i∉priorIds) (read_ : read tr.fed.heap i f=some w)
    (one : f≠1) (four : f≠4) (eight : f≠8) :
    read h i f=some w := by
  have rd := allocated_read fin.job.allocation read_
  have off : i∉batch.dead := fun hit => apart (fin.in_old hit)
  have pub : post.archivePrivate room dir addr batch.pub i := by
    rw [←fin.job.parent] at safe
    exact safe
  have protected_ : i∉batch.P := by
    intro found
    have backed := fin.run.reserve.backed
    rw [←fin.job.parent] at backed
    obtain ⟨q,rfl⟩ := backed _ found
    exact safe.2.1 q true rfl
  have before := (drop_read z.heap f off).trans rd
  have atCommit := (fin.pass.writes.frame i f (.inl protected_) (.inr one) (.inr eight)
    (.inr ⟨one,four⟩)).trans before
  exact ((fin.frame.private_ i (fin.pass.isolated pub) (Retained.read_live atCommit)).2.1 f).trans atCommit

end DCH.Merger.Physical.PaperReplace
