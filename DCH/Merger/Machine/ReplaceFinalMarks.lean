module

public import DCH.Merger.Machine.ReplaceFinalRows

/-! Project the published archive onto the next call's domain. Retired rooms disappear and surviving source shells use the new locator table. -/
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

theorem FinalRows.forward (fin : finished_) :
    MarkedSites h trFaces trPublic trGuards after_ start batch.retained newP (J).points
      (locate es') (fun q => room q true) d := by
  have sub : newP⊆batch.P := by
    rintro _ ⟨q,m,rfl⟩
    change room q true∈batch.P
    exact (fin.layout.domain _ m).2 ▸ batch.private_ q
  have routed {c} (m : c∈post.chain false++post.chain true)
      (r : Routing h post.loc (fun q => room q true) c) :
      Routing h (locate es') (fun q => room q true) c := by
    have pt := fin.bridge.coordinates.mp (List.mem_map_of_mem (f:=Cell.point) m)
    exact ⟨r.payload,by rw [fin.agree _ pt];exact r.backlink,by rw [fin.agree _ pt];exact r.target,r.live⟩
  rw [←fin.run.public_,←fin.run.ids,←fin.run.base,←fin.job.parent]
  have site := fin.site
  have resident := site.resident
  refine ⟨⟨resident.image,resident.directory,resident.unique,?_,resident.incidence⟩,site.header,?_⟩
  · intro row mr
    obtain ⟨priv,data⟩ := resident.data row mr
    refine ⟨fun a b ends => ⟨fun i => (priv _ _ ends).1 (sub i),fun i => (priv _ _ ends).2 (sub i)⟩,?_⟩
    intro a b ends ep me pair mp
    have src := fin.layout.sources row mr _ _ ends ep me pair mp
    have hold := data _ _ ends ep me pair mp
    exact ⟨routed src.1 hold.1,routed src.2 hold.2⟩
  · refine site.marks.imp ?_
    intro key row rec_
    refine ⟨fun m => rec_.sitePrivate (sub m),rec_.publicId,?_,rec_.next⟩
    intro q m
    exact ⟨fun i => (rec_.crossing q m).1 (sub i),(rec_.crossing q m).2⟩

theorem FinalRows.event_names (fin : finished_) :
    ∀a∈finiteTags (J),(trOwners a.point).publicId=dest a := by
  intro a ma
  change (publicEvent trOwners a.point).addr=_
  rw [←fin.run.public_,←fin.job.parent]
  exact fin.names _ ma

theorem FinalRows.inner (_fin : finished_) :
    ∀x∈Set.Icc first.point.1 last.point.1,InnerSpan (UpperChain S) x ∧ InnerSpan (UpperChain T) x := by
  rw [batch.sameLow,batch.sameHigh]
  exact batch.dom

end DCH.Merger.Physical.PaperReplace
