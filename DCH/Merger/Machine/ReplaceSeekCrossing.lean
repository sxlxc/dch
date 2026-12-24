module

public import DCH.Merger.Machine.ReplaceSiteLayout
public import DCH.Merger.Machine.LostEqualitySeekPoint

/-! Classify each emitted crossing by an actual walk of the old
marked interval. The static guard bound justifies a fixed visit
allowance. The result uses the old public identity exactly on the
surviving finite events, including the right endpoint. -/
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

theorem WindowGeometry.emitted (x : WindowGeometry (I:=I) (d:=d) (p:=p) (L:=L) patch)
    (legal : LegalReplace I d p L) (gp : GeneralPosition (J).points) (ex : exclusive (J))
    {q} (m : q∈patch.window.live.rightCrossings) : finiteTag q∈finiteTags (J) := by
  obtain ⟨z,mz,id⟩ := List.mem_filterMap.mp m
  have window : after_.records=patch.window.before.records++(patch.window.live.records++patch.window.after.records) := by
    simpa only [Sites.append_records] using congrArg Sites.records patch.window.same
  exact x.crossing legal gp ex (List.mem_map_of_mem (f:=ownerKey)
    (window ▸ List.mem_append_right _ (List.mem_append_left _ mz))) id

theorem WindowGeometry.repeated (x : WindowGeometry (I:=I) (d:=d) (p:=p) (L:=L) patch)
    (ok : I.Legal) (legal : LegalReplace I d p L) (gp : GeneralPosition I.points) (gp' : GeneralPosition (J).points)
    (ex : exclusive I) (ex' : exclusive (J)) {q} (m : q∈patch.window.live.rightCrossings) :
    q∈patch.old.localPart.live.rightCrossings ↔ finiteTag q∈finiteTags I := by
  have fresh := (patch_tags ok legal gp gp' ex ex' x.edit x.low x.high patch x.sameLow x.sameHigh
    x.width x.lo x.hi x.cutsOld x.cuts x.dom).2
  have diff := Finset.ext_iff.mp fresh (finiteTag q)
  have current := x.emitted legal gp' ex' m
  simp only [Finset.mem_sdiff,List.mem_toFinset,List.mem_map,finiteTag,Tagged.mk.injEq,
    true_and,and_true,exists_eq_right,m] at diff
  apply not_iff_not.mp
  simpa only [finiteTag,current,true_and,show (⟨q,.finite⟩ : Tagged)∈finiteTags (J) from current] using diff

theorem WindowGeometry.seek (x : WindowGeometry (I:=I) (d:=d) (p:=p) (L:=L) patch)
    (stream : PhaseStream patch arr phaseWork) (ok : I.Legal) (legal : LegalReplace I d p L) (gp : GeneralPosition I.points) (gp' : GeneralPosition (J).points)
    (ex : exclusive I) (ex' : exclusive (J))
    (seg : Segment s.heap stop oldRows)
    (markers : Marks s.heap P pub (patch.old.localPart.live.records.map ownerKey) oldRows)
    (cols : ∀q,(pub q).column=q.1) (located : ∀z∈finiteTags I,(pub z.point).addr=addr z)
    {q} (m : q∈patch.window.live.rightCrossings) {num den : ℝ} (pos : 0<den) (col : num=q.1*den) :
    let call := seekMarker s.heap num den stop 26 (headTo stop oldRows)
    call.ret=some (if finiteTag q∈finiteTags I then some (addr (finiteTag q)) else none) ∧ call.time≤391 := by
  obtain ⟨out,bill⟩ := seek_crossing patch.old.localPart.live seg markers cols stream.oldSize (right_eq m) pos col
  refine ⟨?_,bill⟩
  simp only [out,x.repeated ok legal gp gp' ex ex' m]
  split
  · rename_i mem
    exact congrArg (fun j => some (some j)) (located _ mem)
  · rfl

end DCH.Merger.Physical.PaperReplace
