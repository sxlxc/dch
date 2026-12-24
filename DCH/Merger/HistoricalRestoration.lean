module

public import DCH.Merger.HistoricalRepair
import Mathlib.Tactic

/-! Assemble old-site initialization and the two actual refinements on
the original hulls and their shortcut families. The ordinary guarded
working-slab theorem uses no supplied list of new equalities or new sites. -/

@[expose] public section
noncomputable section
namespace DCH.Merger.Historical
open Set Overlay TreeSplitter

variable {S T V : Finset Point} {G H K : Finset Shortcut}
local notation "U" => discretize T H
local notation "D" => discretize S K
local notation "Old" => SiteEnd S V G

theorem updated_guard {p : Old} (a : Updated T U H p)
    (guard : roof (UpperChain S) p.point.1≤roof (UpperChain U) p.point.1) :
    ∃ v : SiteEnd S T H, v.point.1=p.point.1 := by
  cases a with
  | selected p f =>
    cases f with
    | retains c eq => exact ⟨.selected c,congrArg Prod.fst eq.symm⟩
    | inverted above => exact (above.not_ge ((RoofSite.vertex_height p.rays.vertex).le.trans guard)).elim
  | equality e z eq => exact ⟨.equality z,congrArg Prod.fst eq⟩
  | lost e above => exact (above.not_ge (e.height.le.trans guard)).elim

theorem repair_both {table : CandidateTable S} {p q : Old} (sites : Sites table p q)
    (gp : GeneralPosition (S ∪ T : Finset Point)) (dis : Disjoint S T)
    (cuts : ∀ h ∈ H, h.Local (upperClosure S) (upperClosure T)) (reverseCuts : ∀ k ∈ K, k.Local (upperClosure T) (upperClosure S))
    (shrinking : clippedRegion (upperClosure T) H ⊆ clippedRegion (upperClosure V) G)
    (domains : ∀ x ∈ Icc p.point.1 q.point.1, InnerSpan (UpperChain S) x ∧ InnerSpan (UpperChain T) x)
    (guards : roof (UpperChain S) p.point.1 ≤ cap T H p.point.1 ∧ roof (UpperChain S) q.point.1 ≤ cap T H q.point.1)
    (width : p.point.1 < q.point.1)
    (arr : ColumnArray (UpperChain U)) (reverseArr : ColumnArray (UpperChain T)) (records : CandidateTable T)
    (valid : ∀ x ∈ Icc p.point.1 q.point.1, arr.Valid x) (vRev : ∀ x ∈ Icc p.point.1 q.point.1, reverseArr.Valid x) :
    ∃ (a : Updated T U H p) (found : List (SiteBand S T H)) (certs : List (List (CertifiedPiece S T H K)))
      (last : ColumnArray (UpperChain T)) (lookup : ℕ),
      Pass (sharpWindows S U) sites a arr found ∧
      (∀ z : Point, z.1 ∈ Icc p.point.1 q.point.1 →
        ((∃ e ∈ found.flatMap SiteBand.handles, e.point=z) ↔ z ∈ upperHull S ∧ z ∈ upperHull T)) ∧
      StoredSecond (sharpWindows T D) records reverseArr (SiteBand.fuse found) last certs lookup ∧
      lookup+SplitArray.potential last.keys.size ≤ SplitArray.potential reverseArr.keys.size+23*(SiteBand.fuse found).length ∧
      CertifiedPiece.Tiles p.point.1 q.point.1 certs.flatten ∧
      (∀ z∈certs.flatten, Nonempty (z.Archived table records)) ∧
      (∃ (start finish : SiteEnd S T H) (next : Sites table start finish),
        start.point.1=p.point.1 ∧ finish.point.1=q.point.1 ∧ next.bands=SiteBand.fuse found) ∧
      let z := arr.splitSites sites.cuts
      z.work+(z.cuts.map (fun e => SplitArray.potential e.1.keys.size)).sum+SplitArray.potential z.last.keys.size ≤
        SplitArray.potential arr.keys.size+11*sites.cuts.length := by
  have sp {L : List Point} {x : ℝ} (h : InnerSpan L x) : Spans L x :=
    ⟨let ⟨p,hp,le⟩ := h.1; ⟨p,hp,le.le⟩,let ⟨p,hp,le⟩ := h.2; ⟨p,hp,le.le⟩⟩
  have ord (a : Point) (mem : a ∈ upperVertices S) : a ∉ upperHull T :=
    no_partner_boundary gp (upperVertices_subset _ mem) (Finset.disjoint_left.mp dis (upperVertices_subset _ mem))
  have swap : GeneralPosition (T ∪ S : Finset Point) := by rwa [Finset.union_comm]
  have ord' (a : Point) (mem : a ∈ upperVertices T) : a ∉ upperHull S :=
    no_partner_boundary swap (upperVertices_subset _ mem) (Finset.disjoint_left.mp dis.symm (upperVertices_subset _ mem))
  have forward := RoofSite.of_shortcuts cuts (fun x h => (domains x h).2) (fun x h => sp (domains x h).1) (fun v h _ => ord v h)
  have reverse := RoofSite.of_shortcuts reverseCuts (fun x h => (domains x h).1) (fun x h => sp (domains x h).2) (fun v h _ => ord' v h)
  obtain ⟨a,found,_,steps,tile,search⟩ := repair (sharpWindows S U) sites arr valid forward shrinking
  have lo := discretize_height (H := H) (sp (domains _ ⟨le_rfl,width.le⟩).2)
  have hi := discretize_height (H := H) (sp (domains _ ⟨width.le,le_rfl⟩).2)
  obtain ⟨certs,last,lookup,runs,tiles⟩ := complete_stored_phases tile forward reverse cuts reverseCuts domains
    ⟨guards.1.trans_eq lo.symm,guards.2.trans_eq hi.symm⟩ (sharpWindows T D) records reverseArr vRev
  have lower := guards.1.trans_eq lo.symm
  have upper := guards.2.trans_eq hi.symm
  obtain ⟨start,starts⟩ := updated_guard a lower
  have ready : Available table (SiteBand.fuse found) := fun p q mem => steps.available p q ((SiteBand.fuse_normal p q).mp mem)
  obtain ⟨finish,next,oldBands,ends⟩ := of_fused (SiteBand.fuse_correct tile forward) ready ⟨lower,upper⟩ start starts
  exact ⟨a,found,certs,last,lookup,steps,fun _ h => tile.exact_equalities forward width cuts gp dis domains h,
    runs,runs.lookup_cost,tiles,runs.archived ready,⟨_,_,next,starts,ends,oldBands⟩,search⟩

end DCH.Merger.Historical
