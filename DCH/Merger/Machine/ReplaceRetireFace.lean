module

public import DCH.Merger.Machine.ReplaceRetireOwner

/-! Old faces can be freed for both lost crossings and newly issued faces. The fixed input identifies an event from its column in either version of the archive. -/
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

theorem tag_column (ok : I.Legal) (gp : GeneralPosition I.points) (ex : exclusive I)
    (d : Bool) {q} (m : tagged I q) : atColumn (I.side (!d)).toFinset q.1=finiteTag q := by
  have graph := ((finite_member ok gp ex d (z:=finiteTag q) rfl).mp (Finset.mem_filter.mp m).1).1
  have ht : q.2=roof (UpperChain (I.side (!d)).toFinset) q.1 := ((graph_roof (upperChain_increasing _) _).mp graph).2
  exact congrArg finiteTag (Prod.ext rfl ht.symm)

theorem same_point (ok : I.Legal) (gp : GeneralPosition I.points) (ex : exclusive I)
    (legal : LegalReplace I d p L) (gp' : GeneralPosition (J).points) (ex' : exclusive (J))
    {q y} (m : tagged I q) (live : tagged (J) y) (eq : q.1=y.1) : q=y := by
  have prev := tag_column ok gp ex d m
  have curr := tag_column legal.result gp' ex' d live
  rw [fixed_source,←eq,prev] at curr
  exact congrArg Tagged.point curr

theorem updated_address (run : traced_) {q} (m : q∈emitted_) : (trFaces q).addr=(atCross q).face.addr := by
  rw [run.fresh,updated_at_inner faces run.resolve m]

theorem retire_face (fin : finished_) (fresh : issues_) (input : input_) (reg : reg_)
    (sites : EqualityIndex.Stream v.heap priorRows) (header : read v.heap start 0=some .nil)
    (ok : I.Legal) (legal : LegalReplace I d p L) (gone : p∉(J).points)
    (gp : GeneralPosition I.points) (gp' : GeneralPosition (J).points)
    (ex : exclusive I) (ex' : exclusive (J)) {q}
    (m : tagged I q) (retire : tagged (J) q → q∈emitted_) :
    scrap ((faces q).addr) := by
  have old := reg.stored _ m
  have row := reg.privacy _ m
  have col := (EndRow.allocated fin.run.resolve.alloc old).column
  obtain ⟨saved,off⟩ := fin.framed (base_live fin.run.resolve.alloc row.live) (fresh.old _ row)
    (off_scalar_site old.column sites)
  refine ⟨saved,⟨List.mem_cons.not.mpr (not_or.mpr ⟨(nil_column header old.column).symm,off⟩),?_,?_⟩⟩
  · intro key now g
    exact (nil_column (fin.run.owner_cell fresh input now g).2 col).symm
  · intro y live eq
    have face := (fin.run.before_face fresh input reg sites legal gone gp' ex' live).1
    have columns : (faces q).column=(trFaces y).column := col.unique face.column eq
    rw [reg.cols,tr.plan.cols'] at columns
    have same := same_point ok gp ex legal gp' ex' m live columns
    subst y
    have inside := retire live
    rw [updated_address fin.run inside] at eq
    exact (fresh.fresh _ inside _ (.inl rfl)).1 (eq ▸ row.live)

end Reclaim

end DCH.Merger.Physical.PaperReplace
