module

public import DCH.Merger.Machine.ReplaceReleaseValid

/-! A lost finite equality releases both directional owners. A retained selector, surviving event or newly allocated crossing cannot use either address. -/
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

theorem nil_column {h : Storage} {i j : ℕ} {x : ℝ}
    (idle : read h i 0=some .nil) (col : Column h (j,x)) : i≠j := by
  rintro rfl
  obtain ⟨_,_,num,_⟩ := col
  exact absurd (Option.some.inj (idle.symm.trans num)) (by nofun)

theorem retire_owner (fin : finished_) (fresh : issues_) (input : input_)
    (reg : reg_) (sites : EqualityIndex.Stream v.heap priorRows) (legal : LegalReplace I d p L)
    (gone : p∉(J).points) (gp : GeneralPosition (J).points) (ex : exclusive (J))
    {q} (m : tagged I q) (no : ¬tagged (J) q) (g : Bool) :
    scrap ((owners q).cell g) := by
  have key : registered I d (.inr q) := m
  have was := input.all _ key g
  have safe := fresh.old _ was
  have apart := not_or.mp (List.mem_cons.not.mp (input.layout.off _ key g))
  obtain ⟨saved,off⟩ := fin.framed (base_live fin.run.resolve.alloc was.live) safe apart.2
  refine ⟨saved,⟨List.mem_cons.not.mpr (not_or.mpr ⟨apart.1,off⟩),?_,?_⟩⟩
  · intro j now b
    rcases fresh.origin b now with ⟨before,id⟩|⟨x,mx,none,_,id⟩
    · rw [id]
      intro same
      have eq := input.layout.unique _ key j before g b same
      subst j
      exact no now
    · rw [id]
      intro same
      exact (fresh.fresh _ mx _ (.inr ⟨none,b,rfl⟩)).1 (same ▸ was.live)
  · intro x live
    have face := (fin.run.before_face fresh input reg sites legal gone gp ex live).1
    exact nil_column (allocated_read fin.run.resolve.alloc ((input.index.active (finiteTag q) m).clear g))
      face.column

end Reclaim

end DCH.Merger.Physical.PaperReplace
