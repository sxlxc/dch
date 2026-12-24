module

public import DCH.Merger.Machine.ReplaceRetireOnce

/-! Separation is a consequence of the existing physical representation. The column and null words distinguish the two kinds of rows. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace
open PointerMachine FingerTree.Code SourceSplice SharedHandle SharedHandle.Alignment SharedHandle.Creation BridgeCode TwoSource
open BridgeCode.Capture BridgeCode.RepairBatch BridgeCode.RayScan BridgeCode.CertificateDifference Overlay
open FiniteQueue (Ticket)
open CertificateEventDelta EqualityIndex Historical GuardIndex LostEquality Publish
open WorkingGuard Reestablish
open Cslib.Algorithms.Lean
open scoped Classical


variable {I : Inputs} {d : Bool} {p lo hi : Point} {L : List Point}
local notation "J" => I.replace d p L
local notation "S" => List.toFinset (Inputs.side I (!d))
local notation "V" => List.toFinset (Inputs.side I d)
local notation "T" => List.toFinset (Inputs.side J d)


namespace Reclaim
variable {h k : Storage} {dead : List ℕ} {i j : ℕ}
  {root l r dir : ℕ} {A B : List Cell} {es : List Item} {room : Point→Bool→ℕ}
  {addr : Tagged→ℕ} {old : Ray→Option RayRow} {atlas : Atlas I (fun g => cells g A B)}
  {reg : Fin 10→Word}
local notation "sourceRows" => footprint root l r A B es
local notation "represented" => BridgeImage h I root l r A B es room dir addr old atlas
local notation "saved" id:max => ArchiveRow h I (footprint root l r A B es) room dir addr id

local notation "oldTable" => SharedHandle.Creation.Ready (Memory.mk reg h) I root l r A B es
local notation "newTable" => SharedHandle.Creation.Ready (Memory.mk reg k) I root l r A B es
variable {slots : Bool→Point→Bool→Option ℕ}

local notation "retain" => Public h k I root l r A B es room dir addr

variable {G : Finset Shortcut} {table : CandidateTable (I.side (!d)).toFinset}
  {a b : SiteEnd (I.side (!d)).toFinset (I.side d).toFinset G} {whole : Sites table a b}
  {selected : Point→ℕ} {start : ℕ} {rows : List SiteRow} {owners : Point→OwnerPair} {faces : Point→EndRow}

local notation "registry" mem:max => ArchiveRows mem I d root l r A B es room dir addr G start rows selected owners faces
local notation "rooms" => (fun q => room q true) '' (SetLike.coe (Inputs.points I))
local notation "guide" => guardOf d selected owners
local notation "marked" mem:max => MarkedSites mem faces (publicEvent owners) guide whole start rows rooms I.points
  (locate es) (fun q => room q true) d

local notation "privateRows" => Private h k I d start rows selected owners faces

theorem in_three {q : Point} :
    i∈three (bundle owners faces q) ↔ i=(faces q).addr ∨ ∃g,i=(owners q).cell g := by
  simp [three,bundle,OwnerPair.cell,Bool.exists_bool]

theorem distinct (old : registry h) (layout : OwnerLayout I d start rows selected owners)
    (ok : I.Legal) (gp : GeneralPosition I.points) (ex : exclusive I) : Distinct I owners faces := by
  have pair {q} (m : finiteTag q∈finiteTags I) := old.active (finiteTag q) m
  have away {p q} (mp : finiteTag p∈finiteTags I) (mq : finiteTag q∈finiteTags I) (g) :
      (owners p).cell g≠(faces q).addr :=
    nil_column ((pair mp).clear g) (old.stored _ mq).column
  constructor
  · intro q m
    have diff : (owners q).first≠(owners q).second := (pair m).stored.distinct
    have left : (faces q).addr≠(owners q).first := (away m m false).symm
    have right : (faces q).addr≠(owners q).second := (away m m true).symm
    simp [three,bundle,left,right,diff]
  · intro p mp q mq i one two
    rcases in_three.mp one with rfl|⟨g,rfl⟩ <;> rcases in_three.mp two with eq|⟨f,eq⟩
    · have col : (faces p).column=(faces q).column :=
        (old.stored _ mp).column.unique (old.stored _ mq).column eq
      rw [old.cols,old.cols] at col
      have tags := tag_column ok gp ex d mp
      rw [col,tag_column ok gp ex d mq] at tags
      exact congrArg Tagged.point tags.symm
    · exact (away mq mp f eq.symm).elim
    · exact (away mp mq g eq).elim
    · exact Sum.inr.inj (layout.unique (.inr p) mp (.inr q) mq g f eq)

end Reclaim

end DCH.Merger.Physical.PaperReplace
