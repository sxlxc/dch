module

public import DCH.Merger.Machine.ReplaceBlankPrivate

/-! Both endpoint shells of a finite face survive. Reuse the entire directory, with unchanged physical owner pairs. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace
open PointerMachine FingerTree.Code SourceSplice SharedHandle SharedHandle.Alignment SharedHandle.Creation BridgeCode TwoSource
open BridgeCode.Capture BridgeCode.RepairBatch BridgeCode.RayScan BridgeCode.CertificateDifference Overlay
open FiniteQueue (Ticket)
open CertificateEventDelta EqualityIndex Historical GuardIndex LostEquality Publish
open WorkingGuard Reestablish
open scoped Classical

variable {was : Storage} {t v : Mem} {I : Inputs} {d : Bool} {p : Point} {L : List Point} {root l r : ℕ}
  {A B : List Cell} {es : List Item} {xs : List Cell} {slots : Bool→Point→Bool→Option ℕ}
  {post : SplicePost was t I d p L root l r A B es xs slots} {prior room : Point→Bool→ℕ}
local notation "J" => I.replace d p L

variable {dir : ℕ} {addr : Tagged→ℕ} {old : Ray→Option RayRow} {ent : BridgeEntry post prior v room}
  {atlas : Atlas I (fun g => cells g A B)} {handle : ℕ} {reuse : Point → Option ℕ} {csp : ℕ}
local notation "S" => List.toFinset (Inputs.side I (!d))
local notation "V" => List.toFinset (Inputs.side I d)
local notation "T" => List.toFinset (Inputs.side J d)
local notation "before_" => BridgeImage was I root l r A B es prior dir addr old atlas

variable {pub faces : Point → EndRow} {owners : Point → OwnerPair}
  {h : Storage} {es' : List Item} {dest : Tagged→ℕ} {start : ℕ} {priorRows : List SiteRow}
  {selected : Point→ℕ} {G : Finset Shortcut}
local notation "returned_" => Preserved post v room dir addr (publicEvent owners) h es' dest
local notation "input_" => OwnerInput post v start priorRows selected owners room dir addr
local notation "idx_" => GuardRegistry post v room dir addr start priorRows selected owners
local notation "reg_" => FaceRegistry post v room dir addr faces G
local notation "endRows" => footprint root l r (SplicePost.chain post false) (SplicePost.chain post true) es'
local notation "arrived" => ArchiveRow h (I.replace d p L) endRows room dir dest

variable {lo hi : Point} {ranges : List CutGuard}
local notation "quiet_" => SourceFace.Blank (SplicePost.view post) V T G ranges lo hi
local notation "newSrc" => fun g => cells g (SplicePost.chain post false) (SplicePost.chain post true)
local notation "afterRows" => ArchiveRows h (I.replace d p L) d root l r (SplicePost.chain post false)
  (SplicePost.chain post true) es' room dir dest G start priorRows selected owners faces

theorem blank_facing (edit : quiet_) (cuts : ∀k∈G,k.Local (upperClosure S) (upperClosure V)) (reg : reg_) (e : EdgeEquality S T G) :
    Facing e (faces e.point).pair := by
  apply outside_facing edit.valid edit.left edit.right edit.shrinking faces reg.edges
  have no := edit.no_equal cuts (edit.original e)
  exact (lt_or_ge e.point.1 lo.1).imp_right (fun low => lt_of_not_ge fun high => no ⟨low,high⟩)

theorem Preserved.registry (out : returned_) (initial : input_) (reg : reg_)
    (edit : quiet_) (cuts : ∀k∈G,k.Local (upperClosure S) (upperClosure V)) (same : finiteTags (J)=finiteTags I)
    (legal : LegalReplace I d p L) (gp' : GeneralPosition (J).points) (ex' : exclusive (J))
    (gone : p∉(J).points) :
    afterRows := by
  have idx := initial.index
  have active (k) (m : registered (J) d k) := registered_prior same m
  have current (q) (m : finiteTag q∈finiteTags (J)) : finiteTag q∈finiteTags I := same ▸ m
  refine ⟨(out.row idx.header).1,fun row m => (out.row (idx.sites row m)).1,
    fun z m => (out.frame.event z m).1,fun _ m => out.active initial same m,
    fun z m g => (out.row (initial.pair (same ▸ m) g)).1,
    fun k m => (out.row (idx.cells k (active k m))).1,
    fun k m => ((out.row (idx.cells k (active k m))).2 0).trans (idx.idle _ (active k m)),
    fun k m => idx.separate k (active k m),
    fun k m j n => idx.unique k (active k m) j (active j n),
    reg.cols,?_,fun q m => out.stored (reg.privacy q (current q m)) (reg.stored _ (current q m)),
    fun q m => (out.row (reg.privacy q (current q m))).1,?_⟩
  · rw [fixed_source]
    exact blank_facing edit cuts reg
  intro q m
  obtain ⟨pos,apart⟩ := input_geometry (J) d gp' ex'
  obtain ⟨one,two⟩ := (finite_member legal.result gp' ex' d (z:=finiteTag q) rfl).mp
    (Finset.mem_filter.mp m).1
  rw [fixed_source] at pos apart one
  obtain ⟨e,eq⟩ := finite_edge pos apart
    (fun k hk => (cuts k hk).shrink Set.Subset.rfl edit.shrinking) one two
  change e.point=q at eq
  subst q
  have src : cells d (post.chain false) (post.chain true)=post.chain d := by cases d <;> rfl
  rw [src]
  exact reg.live_edge gone (current _ m) (blank_facing edit cuts reg e)

end DCH.Merger.Physical.PaperReplace
