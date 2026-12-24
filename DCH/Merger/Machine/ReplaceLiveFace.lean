module

public import DCH.Merger.Machine.ReplaceFinalPairs

/-! Populate the face table over the entire new set of finite crossings. A surviving face keeps its old shells and an interior visit installs the two actual source addresses. -/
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

open Set

theorem finite_edge {X Y : Finset Point} {G : Finset Shortcut} {q : Point}
    (gp : GeneralPosition (X∪Y : Finset Point)) (dis : Disjoint X Y)
    (cuts : ∀g∈G,g.Local (upperClosure X) (upperClosure Y))
    (one : Graph (edges (UpperChain X)) q) (two : Graph (edges (UpperChain Y)) q) :
    ∃g : EdgeEquality X Y G,g.point=q := by
  have front := (upperHull_iff_graph_or_ray q).mpr (Or.inl two)
  have upper := (upperHull_iff_graph_or_ray q).mpr (Or.inl one)
  have member : q∈upperClosure X := (isClosed_upperClosure X).closure_eq ▸ upper.1
  obtain ⟨edge,me,at_⟩ := one
  obtain ⟨adj,span⟩ := proper_edge gp dis me at_ front
  exact ⟨⟨q,edge.l,edge.r,adj,openSegment_subset_segment ℝ _ _
    (mem_openSegment_of_edgeHeight span.1 span.2 at_.2),span,(front_unchanged cuts member).mpr front⟩,rfl⟩

theorem FaceFor.side_shells {h : Storage} {o : OwnerPair} {side : Bool} {proposal : Proposal}
    {src : Bool→List Cell} {row : EndRow} {x : ℝ} (snapshot : FaceFor h o side proposal x row)
    (pair : Sweep.SourcePair (src false) (src true) proposal) :
    ∀z∈row.edge,z.1∈src side ∧ z.2∈src side := by
  intro z m
  rw [snapshot.edge] at m
  obtain rfl := Option.some.inj m
  cases side
  · exact pair.left.members
  · exact pair.right.members

theorem FaceRegistry.live_edge (reg : reg_) (gone : p∉(J).points) {q} (old : finiteTag q∈finiteTags I)
    {g : EdgeEquality S T G} (face : Facing g (faces q).pair) :
    ∀z∈(faces q).edge,z.1∈post.chain d ∧ z.2∈post.chain d := by
  have keep (c : Cell) (m : c∈cells d A B) (pt : c.point∈upperVertices T) : c∈post.chain d := by
    apply post.keep_shell m
    intro same
    apply gone
    have obs : p∈T := (congrArg (fun z => z∈T) same).mp (upperVertices_subset _ pt)
    cases d
    · exact Finset.mem_union_left _ obs
    · exact Finset.mem_union_right _ obs
  intro z mz
  have read_ := reg.shells _ old _ mz
  have at_ : (faces q).edge=some z := mz
  rw [EndRow.pair,at_] at face
  have adj : Adjacent (upperVertices T) z.1.point z.2.point := face.1
  exact ⟨keep _ read_.1 adj.1,keep _ read_.2 adj.2.1⟩

end DCH.Merger.Physical.PaperReplace
