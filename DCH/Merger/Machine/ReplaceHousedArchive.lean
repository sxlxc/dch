module

public import DCH.Merger.Machine.ReplaceFinalRegistry
public import DCH.Merger.Machine.ReplaceSlabState

/-! The part of a slab that stores the sources, bridge index, both equality slots, owner cells and forward directory. Use the same invariant before and after. -/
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

structure Housed (img : SourceImage I) (d : Bool)
    {X : Finset Point} {G : Finset Shortcut} {table : CandidateTable X}
    {a b : SiteEnd X (I.side d).toFinset G} (ss : Sites table a b)
    (start : ℕ) (rows : List SiteRow) (selected : Point→ℕ) (owners : Point→OwnerPair) (faces : Point→EndRow) : Prop where
  source : X=(I.side (!d)).toFinset
  links : img.links
  eqs : img.cache
  registry : ArchiveRows img.heap I d img.root img.l img.r img.A img.B img.es img.room img.dir img.addr G
    start rows selected owners faces
  placement : OwnerLayout I d start rows selected owners
  marked : MarkedSites img.heap faces (publicEvent owners) (guardOf d selected owners) ss
    start rows ((fun q => img.room q true) '' (I.points : Set Point)) I.points
    (locate img.es) (fun q => img.room q true) d
  inner : InteriorDomain X (I.side d).toFinset a.point b.point
  cuts : ∀g∈G,g.Local (upperClosure X) (upperClosure (I.side d).toFinset)

theorem Slab.Resident.housed {img : SourceImage I} {u : Slab I d} (resident : u.Resident img)
    (placement : OwnerLayout I d u.start u.rows u.selected u.owners) :
    Housed img d u.whole u.start u.rows u.selected u.owners u.faces :=
  ⟨rfl,resident.bridge,resident.eqs,resident.rows,placement,resident.archive,
    resident.inner,resident.marks.geometry.localCut⟩

theorem FinalRows.housed (fin : finished_) (ent : BridgeEntry post prior v room)
    (eqs : EqualityFields was prior slots (fun g => cells g A B))
    (fresh : issues_) (input : input_) (reg : reg_) (sites : EqualityIndex.Stream v.heap priorRows)
    (legal : LegalReplace I d p L) (gone : p∉(J).points) (gp : GeneralPosition (J).points) (ex : exclusive (J)) :
    let img : SourceImage (J) :=
      ⟨h,root,l,r,post.chain false,post.chain true,es',room,dir,dest,now,next,keptSlots d newLog slots⟩
    Housed img d after_ start batch.retained selected trOwners trFaces := by
  refine ⟨?_,fin.bridge,fin.run.cache ent eqs,fin.registry fresh input reg sites legal gone gp ex,
    fin.owner_layout fresh input,fin.forward,fin.inner,tr.plan.cuts⟩
  rw [fixedSide]

end DCH.Merger.Physical.PaperReplace
