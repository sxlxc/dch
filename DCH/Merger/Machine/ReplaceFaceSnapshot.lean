module

public import DCH.Merger.Machine.ReplaceLiveFace
public import DCH.Merger.Machine.ReplaceSlabIndex

/-! Both the reused and newly computed faces have source cells on the edited side. Separate their scalar columns from the transient guard queue and the retired site links. -/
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

theorem off_scalar_site {h : Storage} {i : ℕ} {x : ℝ} {rows : List SiteRow} (col : Column h (i,x))
    (sites : EqualityIndex.Stream h rows) : i∉rows.map SiteRow.addr := by
  induction rows with
  | nil => simp
  | cons row rows ih =>
    intro hit
    rcases List.mem_cons.mp hit with rfl|hit
    · obtain ⟨_,_,rd,_⟩ := col
      have eq := Option.some.inj (rd.symm.trans sites.1.2.1)
      cases e : row.ends <;> simp [e,name] at eq
    · exact ih sites.2 hit

theorem RecordTrace.Valid.before_face (run : traced_) (fresh : issues_) (input : input_) (reg : reg_)
    (sites : EqualityIndex.Stream v.heap priorRows) (legal : LegalReplace I d p L)
    (gone : p∉(J).points) (gp : GeneralPosition (J).points) (ex : exclusive (J))
    {q} (m : finiteTag q∈finiteTags (J)) :
    (trFaces q).Stored tr.cross.heap ∧ private_ (trFaces q).addr ∧ (trFaces q).addr∉priorIds ∧
    ∀z∈(trFaces q).edge,z.1∈post.chain d ∧ z.2∈post.chain d := by
  obtain ⟨geo,dis⟩ := input_geometry (J) d gp ex
  obtain ⟨one,two⟩ := (finite_member legal.result gp ex d (z:=finiteTag q) rfl).mp (Finset.mem_filter.mp m).1
  rw [fixedSide] at geo dis one
  obtain ⟨g,id⟩ := finite_edge geo dis tr.plan.cuts one two
  change g.point=q at id
  subst q
  have facing := tr.plan.newEdges g
  rw [run.fresh] at facing ⊢
  by_cases inside : patch.old.low.point.1<g.point.1 ∧ g.point.1<patch.old.high.point.1
  · have hit := tr.plan.toWindowGeometry.complete_face gp ex (g:=g) inside
    rw [updated_at_inner faces run.resolve hit]
    obtain ⟨newRow,kept⟩ := fresh.fresh _ hit _ (.inl rfl)
    have face := (run.resolve.data _ hit).face
    exact ⟨face.stored,kept,fun m => newRow (input.index.resident (.tail _ m)),
      FaceFor.side_shells (src:=post.chain) face (run.pair _ hit)⟩
  · have old : finiteTag g.point∈finiteTags I := by
      by_contra no
      have limits := interior_range (fresh.births _ m no)
      rw [patch.lowColumn,patch.highColumn] at limits
      exact inside limits
    simp only [updatedFaces,inside,↓reduceIte] at facing ⊢
    exact ⟨EndRow.allocated run.resolve.alloc (reg.stored _ old),fresh.old _ (reg.privacy _ old),
      off_scalar_site (reg.stored _ old).column sites,reg.live_edge gone old facing⟩

end DCH.Merger.Physical.PaperReplace
