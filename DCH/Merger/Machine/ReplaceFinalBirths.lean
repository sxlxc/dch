module

public import DCH.Merger.Machine.ReplaceFinalSites

/-! Separate old private addresses from finite births. The proof treats the two freshly allocated owner cells symmetrically. -/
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

structure RecordTrace.Issues (tr : RecordTrace (I:=I) (d:=d) (p:=p) (L:=L) patch)
    (post : SplicePost was t I d p L root l r A B es xs slots) (v : Mem) (owners : Point→OwnerPair)
    (room : Point→Bool→ℕ) (dir : ℕ) (addr : Tagged→ℕ) : Prop where
  births : ∀q,finiteTag q∈finiteTags (J) → finiteTag q∉finiteTags I → q∈emitted_
  old : ∀j,ReservedRow post v room dir addr j → post.archivePrivate room dir addr tr.plan.pub j
  fresh : ∀q∈emitted_,∀j,j=(tr.items q).face.addr ∨
    (knownOwners I owners q=none ∧ ∃g,j=(tr.items q).owners.cell g) →
    j∉v.heap.keys ∧ post.archivePrivate room dir addr tr.plan.pub j

local notation "issues_" => RecordTrace.Issues tr post v owners room dir addr

theorem RecordTrace.Valid.issues (run : traced_) (stream : PhaseStream patch arr phaseWork) (ok : I.Legal)
    (legal : LegalReplace I d p L) (gp : GeneralPosition I.points) (gp' : GeneralPosition (J).points)
    (ex : exclusive I) (ex' : exclusive (J)) (prot : ent.ProtectedEvents dir addr) : issues_ := by
  have change := tr.plan.toWindowGeometry.inner_births stream ok legal gp gp' ex ex'
  have missing {q} (absent : finiteTag q∉finiteTags I) : atInput q=none := ite_eq_right absent
  have locate {a} (m : a∈changes_) : a.point∈emitted_ ∧ atInput a.point=none := by
    obtain ⟨q,mq,rfl,absent⟩ := (change a).mp m
    exact ⟨mq,missing absent⟩
  have pub {a} (m : a∈changes_) : (tr.plan.pub a.point).addr=(tr.items a.point).owners.publicId := by
    rw [run.public_,publicEvent,published_at run.resolve (locate m).1]
  refine ⟨fun q yes no => (locate (a:=finiteTag q) (Finset.mem_sdiff.mpr ⟨yes,no⟩)).1,?_,?_⟩
  · intro j row
    refine ⟨row.public_,row.rooms,row.directory,row.events,?_⟩
    intro a ma eq
    rw [pub ma] at eq
    have m := locate ma
    exact run.resolve.issued m.1 m.2 List.mem_cons_self (eq ▸ row.live)
  · intro q mq j born
    have mem : j∈(tr.items q).ids (atInput q) := by
      rcases born with rfl|⟨absent,g,rfl⟩
      · exact List.mem_cons_self
      · simp [Binding.ids,absent,(tr.items q).cell_member g]
    have fresh := run.resolve.fresh mq mem
    refine ⟨fresh,fun m => fresh (ent.public_live m),fun x g e => fresh (e ▸ ent.allRooms x g),
      fun eq => fresh (eq.symm ▸ prot.directory.1),fun a ma eq => fresh (eq.symm ▸ (prot.event a ma).1),?_⟩
    intro a ma eq
    rw [pub ma] at eq
    obtain ⟨mr,absent⟩ := locate ma
    have other : j∈(tr.items a.point).ids (atInput a.point) := by
      simp [Binding.ids,absent,OwnerPair.ids,eq]
    have same := run.resolve.separate mq mr mem other
    subst q
    have uniq := run.resolve.row_distinct mr
    simp only [Binding.ids,absent,Option.isSome_none,Bool.false_eq_true,↓reduceIte,OwnerPair.ids,List.nodup_cons,
      List.mem_cons,List.not_mem_nil,or_false,not_or] at uniq
    rcases born with rfl|⟨_,g,rfl⟩
    · exact uniq.1.1 eq
    · cases g
      · exact uniq.2.1.1 eq.symm
      · exact uniq.2.1.2 eq.symm

end DCH.Merger.Physical.PaperReplace
