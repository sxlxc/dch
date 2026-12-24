module

public import DCH.Merger.Machine.LostEqualitySeekMarker
public import DCH.Merger.Machine.LostEqualityPatchTags

/-! The column test compares points in the same stationary roof.
In particular it cannot confuse distinct surviving public handles. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace.EqualityIndex
open PointerMachine FingerTree.Code SourceSplice SharedHandle BridgeCode Publish Historical
open Overlay CertificateEventDelta GuardIndex
open scoped Classical

variable {S V T : Finset Point} {G : Finset Shortcut} {table : CandidateTable S}
  {a b : SiteEnd S V G} {xs : List SiteRow} {stop : Word} {pub : Point→EndRow}
  {h : Storage} {P : Set ℕ}

theorem right_eq {ss : Sites table a b} {q : Point} (m : q∈ss.rightCrossings) :
    atColumn S q.1=finiteTag q := by
  obtain ⟨z,_,val⟩ := List.mem_filterMap.mp m
  cases z with
  | selected => simp [ownerKey,crossingOf] at val
  | equality e =>
    obtain rfl : e.point=q := by simpa [ownerKey,crossingOf] using val
    exact congrArg finiteTag (Prod.ext rfl e.height.symm)

theorem first_crossing (ss : Sites table a b) (pub : Point→EndRow) {q : Point}
    (roof_ : atColumn S q.1=finiteTag q) :
    firstAt q.1 (ss.rightCrossings.map (fun p => ((pub p).addr,p.1)))=
      if q∈ss.rightCrossings then some (pub q).addr else none := by
  have point (z : Point) (mz : z∈ss.rightCrossings) (same : z.1=q.1) : z=q :=
    congrArg Tagged.point ((right_eq mz).symm.trans ((congrArg (atColumn S) same).trans roof_))
  have f (j) (m : (j,q.1)∈ss.rightCrossings.map (fun p => ((pub p).addr,p.1))) : j=(pub q).addr := by
    obtain ⟨z,mz,id⟩ := List.mem_map.mp m
    obtain rfl := point z mz (congrArg Prod.snd id)
    exact (congrArg Prod.fst id).symm
  rw [firstAt_present _ _ _ f]
  congr 1
  apply propext
  constructor
  · intro m
    obtain ⟨z,mz,id⟩ := List.mem_map.mp m
    exact point z mz (congrArg Prod.snd id) ▸ mz
  · intro m
    exact List.mem_map.mpr ⟨q,m,rfl⟩

theorem seek_crossing (ss : Sites table a b) (seg : Segment h stop xs)
    (marks : Marks h P pub (ss.records.map ownerKey) xs) (cols : ∀q,(pub q).column=q.1)
    (small : ss.records.length≤26) {q : Point} (roof_ : atColumn S q.1=finiteTag q)
    {num den : ℝ} (pos : 0<den) (ok : num=q.1*den) :
    let call := seekMarker h num den stop 26 (headTo stop xs)
    call.ret=some (if q∈ss.rightCrossings then some (pub q).addr else none) ∧
    call.time≤391 := by
  subst num
  have bound : xs.length≤26 := by
    rw [←marks.length_eq,List.length_map];exact small
  obtain ⟨res,cost⟩ := seek_marker seg marks q.1 den pos bound
  rw [site_values ss pub cols,first_crossing ss pub roof_] at res
  exact ⟨res,by omega⟩

end DCH.Merger.Physical.PaperReplace.EqualityIndex
