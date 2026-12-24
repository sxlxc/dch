module

public import DCH.Merger.SpliceExtremeLocality
import Mathlib.Tactic

/-! Charge the actual clipped strictly convex inputs inside the edit
to the concrete numerical array generated from its caller packet. -/

@[expose] public section
noncomputable section
namespace DCH.Merger.SpliceView
open Set Overlay
open scoped Classical

theorem window_clipped_vertex {U : Finset Point} {P W Q : List Point} (split : UpperChain U=P++W++Q) (H : Finset Shortcut)
    {p : Point} (upper : p∈ClippedChain U H) (span : Spans W p.1) : p∈ClippedChain W.toFinset H := by
  have src : (W.toFinset : Set Point)⊆U := fun x hx => upperVertices_subset _ (mem_upperChain.mp
    (split ▸ List.mem_append_left _ (List.mem_append_right _ (List.mem_toFinset.mp hx))))
  have sub : clippedRegion (upperClosure W.toFinset) H ⊆ clippedRegion (upperClosure U) H :=
    fun x hx => mem_clippedRegion.mpr ⟨upperClosure_mono src (mem_clippedRegion.mp hx).1,(mem_clippedRegion.mp hx).2⟩
  have full := mem_clippedRegion.mp upper.1
  have base : p∈upperClosure W.toFinset := by
    rw [closure_iff_roof,window_canonical split,window_height split span]
    exact ⟨span,(closure_iff_roof.mp full.1).2⟩
  exact ⟨mem_clippedRegion.mpr ⟨base,full.2⟩,fun _ hx _ hy line => upper.2 (sub hx) (sub hy) line⟩

theorem Valid.patch_vertex {T U : Finset Point} {v : SpliceView} (hv : v.Valid T U) (H : Finset Shortcut)
    {p : Point} (upper : p∈ClippedChain U H) (span : Spans v.patch p.1) : p∈ClippedChain v.patch.toFinset H :=
  window_clipped_vertex hv.new_patch H upper span

theorem AnchorOwners.columns {T U : Finset Point} {v : SpliceView} {H : Finset Shortcut} (a : AnchorOwners v)
    (owners : a.Correct H) (hv : v.Valid T U) (shrinks : upperClosure U ⊆ upperClosure T)
    (dis : (H : Set Shortcut).PairwiseDisjoint (fun k => k.extent (upperClosure T))) :
    (∀ p∈UpperChain (discretize U H), Spans v.patch p.1 → p∈a.array.1) ∧ a.array.1.length≤6*(v.fresh.length+2) := by
  have core := (a.array_correct owners hv shrinks dis).1
  constructor
  · intro p hp hx
    rw [core,mem_upperChain]
    have on : p∈ClippedChain U H := by simpa only [ClippedChain,upperVertices,discretize_exact] using mem_upperChain.mp hp
    simpa only [ClippedChain,upperVertices,discretize_exact] using hv.patch_vertex H on hx
  · let V := v.patch.map a.mark
    have cost := Scan.visits_le (allCutSamples V)
    have ns := samples_length V
    have lV : V.length=v.patch.length := List.length_map ..
    have len := v.patch_length
    change (Scan.build (allCutSamples V)).1.length≤_
    omega

theorem anchor_spans {v : SpliceView} {l r p : Point} (left : v.leftEnd=some l) (right : v.rightEnd=some r)
    (mid : p.1∈Icc l.1 r.1) : Spans v.patch p.1 :=
  ⟨⟨l,by simp [patch,left],mid.1⟩,⟨r,by simp [patch,right],mid.2⟩⟩

end DCH.Merger.SpliceView
