module

public import DCH.Merger.Machine.ReplaceSeekCrossing
public import DCH.Merger.Machine.LostEqualityInterior

/-! The last old and new guard have the same key. Consequently
the fresh interior callbacks are in bijection with the global finite
births, even when the last guard itself is a crossing. -/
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


variable {x : WindowGeometry (I:=I) (d:=d) (p:=p) (L:=L) patch}
  {arr : ColumnArray (UpperChain (discretize ((I.replace d p L).side d).toFinset G))} {phaseWork : ℕ}
  {P : Set ℕ} {pub : Point→EndRow} {oldRows : List SiteRow} {stop : Word}

variable {owners : Point→OwnerPair} {edges : Point→Proposal} {items : Point→Binding} {cost : ℕ} {u : Mem}
local notation "inner_" => interior patch.window.live
local notation "prev_" => patch.old.localPart.live
local notation "change_" => finiteTags (J) \ finiteTags I

def knownOwners (I : Inputs) (owners : Point→OwnerPair) (q : Point) :=
  if finiteTag q∈finiteTags I then some (owners q) else none

theorem last_common (stream : PhaseStream patch arr phaseWork) {q}
    (m : q∈patch.window.live.rightCrossings) (ext : q∉inner_) : q∈(prev_).rightCrossings := by
  have width : patch.old.low.point.1<patch.old.high.point.1 := by
    rw [←patch.lowColumn,←patch.highColumn];exact stream.span
  rw [interior_append _ stream.span] at m
  rw [interior_append _ width,←patch.highOwner]
  exact List.mem_append_right _ ((List.mem_append.mp m).resolve_left ext)

theorem WindowGeometry.inner_births (x : WindowGeometry (I:=I) (d:=d) (p:=p) (L:=L) patch) (stream : PhaseStream patch arr phaseWork)
    (ok : I.Legal) (legal : LegalReplace I d p L) (gp : GeneralPosition I.points) (gp' : GeneralPosition (J).points)
    (ex : exclusive I) (ex' : exclusive (J)) (z : Tagged) :
    z∈change_ ↔ ∃q∈inner_,finiteTag q=z ∧ finiteTag q∉finiteTags I := by
  constructor
  · intro fresh
    have eq := (patch_tags ok legal gp gp' ex ex' x.edit x.low x.high patch x.sameLow x.sameHigh
      x.width x.lo x.hi x.cutsOld x.cuts x.dom).2
    have fresh' := Finset.mem_sdiff.mp (eq.symm ▸ fresh :
      z∈(patch.window.live.rightCrossings.map finiteTag).toFinset\((prev_).rightCrossings.map finiteTag).toFinset)
    obtain ⟨q,member,id⟩ := List.mem_map.mp (List.mem_toFinset.mp fresh'.1)
    refine ⟨q,?_,id,id.symm ▸ (Finset.mem_sdiff.mp fresh).2⟩
    by_contra ext
    exact fresh'.2 (List.mem_toFinset.mpr (List.mem_map.mpr ⟨q,last_common stream member ext,id⟩))
  · rintro ⟨q,m,rfl,absent⟩
    exact Finset.mem_sdiff.mpr ⟨x.emitted legal gp' ex' (interior_right m),absent⟩

theorem WindowGeometry.count_births (x : WindowGeometry (I:=I) (d:=d) (p:=p) (L:=L) patch) (stream : PhaseStream patch arr phaseWork)
    (ok : I.Legal) (legal : LegalReplace I d p L) (gp : GeneralPosition I.points) (gp' : GeneralPosition (J).points)
    (ex : exclusive I) (ex' : exclusive (J)) (owners : Point→OwnerPair) :
    ((inner_).filter fun q => (knownOwners I owners q).isNone).length=(change_).card := by
  let ys := (inner_).filter fun q => (knownOwners I owners q).isNone
  have same : (ys.map finiteTag).toFinset=change_ := by
    ext z
    rw [x.inner_births stream ok legal gp gp' ex ex' z,List.mem_toFinset,List.mem_map]
    simp only [ys,List.mem_filter,knownOwners]
    constructor
    · rintro ⟨q,⟨m,absent⟩,id⟩
      exact ⟨q,m,id,fun h => by simp [h] at absent⟩
    · rintro ⟨q,m,id,absent⟩
      exact ⟨q,⟨m,by simp [absent]⟩,id⟩
  have nd : ys.Nodup := (interior_nodup _ stream.span).filter _
  have tags := nd.map (f:=finiteTag) (fun _ _ e => congrArg (fun z : Tagged => z.point) e)
  rw [←same,List.toFinset_card_of_nodup tags,List.length_map]

end DCH.Merger.Physical.PaperReplace
