module

public import DCH.Merger.Machine.ReplaceBlankBridge

/-! Every private row outside the bridge queues stays in the heap, including the two owner cells for each equality. The committed event directory still points at its original owner. -/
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

theorem Preserved.row (out : Preserved post v room dir addr pub h es' dest)
    {j} (row : ReservedRow post v room dir addr j) :
    arrived j ∧ ∀f,read h j f=read v.heap j f := by
  obtain ⟨live,same,off⟩ := out.frame.private_ j
    ⟨row.public_,row.rooms,row.directory,row.events,by simp [CertificateDifference.addresses]⟩ row.live
  obtain ⟨_,_,image⟩ := out.renewed
  obtain ⟨_,tab⟩ := image.ready
  exact ⟨⟨live,fun mem => row.public_ (.inl (footprint_in_active tab
    (fun q mq => out.names _ (image.coordinates.mp mq)) mem)),fun q _ => row.rooms q,
    row.directory,off⟩,same⟩

theorem registered_prior (same : finiteTags (J)=finiteTags I) {k} (m : registered (J) d k) :
    registered I d k := by
  cases k with
  | inl q => simpa only [registered,fixed_source] using m
  | inr q => simpa only [registered,same] using m

theorem OwnerInput.retain_layout (initial : input_) (same : finiteTags (J)=finiteTags I) :
    OwnerLayout (J) d start priorRows selected owners :=
  ⟨fun key m => initial.layout.off key (registered_prior same m),
    fun key m other n => initial.layout.unique key (registered_prior same m) other (registered_prior same n)⟩

theorem OwnerInput.pair (initial : input_) {z} (m : z∈finiteTags I) (g : Bool) :
    ReservedRow post v room dir addr ((owners z.point).cell g) :=
  initial.all (.inr z.point) (by rw [registered,finite_as_tag m];exact m) g

theorem Preserved.active (out : returned_) (initial : input_) (same : finiteTags (J)=finiteTags I)
    {z} (m : z∈finiteTags (J)) : (owners z.point).Active h := by
  have old : z∈finiteTags I := same ▸ m
  have active := initial.index.active z old
  have link := out.frame.rootLink z m
  have id_ : (owners z.point).publicId=dest z := (out.frame.event z m).1
  rw [←id_] at link
  have first := out.row (initial.pair old false)
  exact ⟨⟨link _ active.stored.root,(first.2 3).trans active.stored.second,
      (out.row (initial.pair old true)).1.live,active.stored.distinct⟩,
    fun g => ((out.row (initial.pair old g)).2 0).trans (active.clear g)⟩

theorem Preserved.stored (out : Preserved post v room dir addr pub h es' dest)
    {e : EndRow} (safe : ReservedRow post v room dir addr e.addr)
    (at_ : e.Stored v.heap) : e.Stored h := by
  have same := (out.row safe).2
  obtain ⟨b,pos,num,den⟩ := at_.column
  exact ⟨⟨b,pos,(same 0).trans num,(same 7).trans den⟩,fun g => (same _).trans (at_.shells g)⟩

end DCH.Merger.Physical.PaperReplace
