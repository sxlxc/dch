module

public import DCH.Merger.Machine.ReplaceFinalBirths

/-! Every registered owner has a private directory cell, including dormant keys and the opposite side of a finite event. -/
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

/-- Both cells of an equality must be separate from the directory,
even when only one side of it is read on the current edit. -/
structure OwnerLayout (I : Inputs) (d : Bool) (start : ℕ) (rows : List SiteRow)
    (selected : Point→ℕ) (owners : Point→OwnerPair) : Prop where
  off : ∀key,registered I d key → ∀g,
    guardOf g selected owners key∉start::rows.map SiteRow.addr
  unique : ∀key,registered I d key → ∀other,registered I d other → ∀g f,
    guardOf g selected owners key=guardOf f selected owners other → key=other

structure OwnerInput (post : SplicePost was t I d p L root l r A B es xs slots) (v : Mem)
    (start : ℕ) (rows : List SiteRow) (selected : Point→ℕ) (owners : Point→OwnerPair)
    (room : Point→Bool→ℕ) (dir : ℕ) (addr : Tagged→ℕ) : Prop where
  layout : OwnerLayout I d start rows selected owners
  index : GuardRegistry post v room dir addr start rows selected owners
  all : ∀key,registered I d key → ∀g,
    ReservedRow post v room dir addr (guardOf g selected owners key)


local notation "issues_" => RecordTrace.Issues tr post v owners room dir addr
local notation "slot_" g:max key:max => guardOf g selected owners key
local notation "reslot_" g:max key:max => guardOf g selected trOwners key
local notation "allBefore" => OwnerLayout I d start priorRows selected owners
local notation "allAfter" => OwnerLayout J d start (PreparedWindow.retained batch) selected trOwners

local notation "input_" => OwnerInput post v start priorRows selected owners room dir addr

theorem ArchiveRows.owner_input (rows : beforeRows) (ent : BridgeEntry post prior v room)
    (rep : before_) (legal : LegalReplace I d p L)
    (input : InputBases was (footprint root l r A B es) xs) (idx : idx_) (sep : allBefore) :
    input_ := by
  refine ⟨sep,idx,?_⟩
  intro key known g
  cases key with
  | inl q => exact idx.cells (.inl q) known
  | inr q => exact ((rows.pair (finiteTag q) known g).preserved ent rep legal input).1

theorem RecordTrace.Issues.origin (fresh : issues_) (g : Bool) {key} (m : registered (J) d key) :
    (registered I d key ∧ reslot_ g key=slot_ g key) ∨
      ∃q∈emitted_,atInput q=none ∧ key=.inr q ∧ reslot_ g key=(tr.items q).owners.cell g := by
  cases key with
  | inl q =>
    change q∈((J).side (!d)).toFinset at m
    rw [fixedSide] at m
    exact .inl ⟨m,rfl⟩
  | inr q =>
    by_cases old_ : finiteTag q∈finiteTags I
    · exact .inl ⟨old_,by simp [guardOf,publishedPairs,old_]⟩
    · exact .inr ⟨q,fresh.births _ m old_,ite_eq_right old_,rfl,by simp [guardOf,publishedPairs,old_]⟩

theorem RecordTrace.Valid.owner_layout (run : traced_) (fresh : issues_) (input : input_) :
    OwnerLayout (J) d start priorRows selected trOwners := by
  have new {q} (miss : atInput q=none) (g) :
      (tr.items q).owners.cell g∈(tr.items q).ids (atInput q) := by
    simp [Binding.ids,miss,(tr.items q).cell_member g]
  constructor
  · intro key m g
    rcases fresh.origin g m with ⟨ok,id⟩|⟨q,mq,no,_,id⟩
    · rw [id];exact input.layout.off key ok g
    · rw [id];exact fun hit => run.resolve.fresh mq (new no g) (input.index.resident hit)
  · intro l ml r mr g f eq
    rcases fresh.origin g ml with ⟨ok,id⟩|⟨q,mq,no,kq,id⟩ <;>
      rcases fresh.origin f mr with ⟨ok',id'⟩|⟨q',mq',no',kq',id'⟩
    · exact input.layout.unique _ ok _ ok' g f (id.symm.trans (eq.trans id'))
    · exact (run.resolve.fresh mq' (new no' f)
        ((id.symm.trans (eq.trans id')) ▸ (input.all _ ok g).live)).elim
    · exact (run.resolve.fresh mq (new no g)
        ((id.symm.trans (eq.trans id')).symm ▸ (input.all _ ok' f).live)).elim
    · have same := run.resolve.separate mq mq' (new no g) ((id.symm.trans (eq.trans id')).symm ▸ new no' f)
      rw [kq,kq',same]

end DCH.Merger.Physical.PaperReplace
