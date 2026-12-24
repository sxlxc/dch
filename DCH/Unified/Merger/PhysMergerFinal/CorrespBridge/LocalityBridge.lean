module
public import DCH.Unified.Merger.PhysMergerFinal.CorrespBridge.StretchPartition
public import DCH.Unified.Merger.PhysMergerFinal.CorrespBridge.ArchiveMarkers
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.CorrespBridge
open Set Filter DCH.Merger DisjointCore PerturbCmp SpineBack Historical GuardIndex DisjointCoreBack SpliceView
open scoped Classical

theorem stretches_of_window {S T : Finset Point} {K H : Finset Shortcut} {E : Finset Point}
    {Z : Set ℝ} {vs : List Point} {k m : ℕ}
    (bands : List (List Point × List Point × MarkerGap S T K)) (tail : List Point)
    (partition : vs = bands.flatMap (fun b => b.1 ++ b.2.1) ++ tail)
    (ends : ∀ b ∈ bands, b.2.2.lo ∈ E ∧ b.2.2.hi ∈ E)
    (zone : ∀ b ∈ bands, Ioo b.2.2.lo.1 b.2.2.hi.1 ⊆ Z)
    (range : ∀ b ∈ bands, ∀ v ∈ b.2.1, v.1 ∈ b.2.2.slab)
    (clip : ∀ b ∈ bands, ∀ v ∈ b.2.1, v ∈ ClippedChain T H)
    (edges : (bands.map (fun b => b.1.length)).sum + tail.length ≤ k) (count : bands.length ≤ m) :
    ∃ n, Stretches T H E Z vs n ∧
      n ≤ k + m + (bands.map (fun b => markerCount E b.2.2.lo.1 b.2.2.hi.1)).sum := by
  let bs := bands.attach.map fun b =>
    (b.1.1, (⟨b.1.2.2.lo,b.1.2.2.hi,b.1.2.1,(ends _ b.2).1,(ends _ b.2).2,
      zone b.1 b.2,range b.1 b.2,clip b.1 b.2⟩ :
      Stretches.InteriorBand T H E Z))
  have run := Stretches.of_band_partition bs tail
  simp only [bs,List.flatMap_def,List.map_map,Function.comp_def,List.length_map,List.length_attach] at run
  rw [List.attach_map_val (l:=bands) (f:=fun b => b.1 ++ b.2.1),
    List.attach_map_val (l:=bands) (f:=fun b => b.1.length),
    List.attach_map_val (l:=bands) (f:=fun b => markerCount E b.2.2.lo.1 b.2.2.hi.1), ← List.flatMap_def] at run
  rw [← partition] at run
  exact ⟨_,run,by omega⟩

theorem covered_of_spaced_stretches {x : Data} {w : SpineBack.Window} {τ : Params} {A : Inputs}
    {d : Bool} {n : ℕ} {ss : List SiteData}
    (spacing : ArchiveSpacing τ (A.side (!d)).toFinset (A.side d).toFinset (x.family τ d) ss)
    (stretch : ∀ (Q : Finset (PointCertificate (A.side (!d)).toFinset (A.side d).toFinset (x.family τ d)))
      (X : Finset (EdgeEquality (A.side (!d)).toFinset (A.side d).toFinset (x.family τ d))),
      Q.image PointCertificate.origin = archiveOrigins τ ss →
      (∀ e : EdgeEquality (A.side (!d)).toFinset (A.side d).toFinset (x.family τ d), e.point ∈ X.image EdgeEquality.point) →
      Stretches (A.side d).toFinset (x.family τ d) (fields Q X)
        (forwardZone (A.side (!d)).toFinset (A.side d).toFinset (x.family τ d))
        ((w.clipped d).map (Loc.eval τ)) n) : Covered x w τ A d n := by
  obtain ⟨Q,X,origin,cross,spaced⟩ := spacing
  exact ⟨fields Q X,spaced,stretch Q X origin cross⟩

/-- A local stretch plan can use the marker set of a particular realized archive. -/
theorem covered_of_archive_fields {x : Data} {w : SpineBack.Window} {τ : Params} {A : Inputs}
    {d : Bool} {n : ℕ} {ss : List SiteData}
    (spacing : ArchiveSpacing τ (A.side (!d)).toFinset (A.side d).toFinset (x.family τ d) ss)
    {Q : Finset (PointCertificate (A.side (!d)).toFinset (A.side d).toFinset (x.family τ d))}
    {X : Finset (EdgeEquality (A.side (!d)).toFinset (A.side d).toFinset (x.family τ d))}
    (origin : Q.image PointCertificate.origin = archiveOrigins τ ss)
    (cross : ∀ e : EdgeEquality (A.side (!d)).toFinset (A.side d).toFinset (x.family τ d),
      e.point ∈ X.image EdgeEquality.point)
    (stretch : Stretches (A.side d).toFinset (x.family τ d) (fields Q X)
      (forwardZone (A.side (!d)).toFinset (A.side d).toFinset (x.family τ d))
      ((w.clipped d).map (Loc.eval τ)) n) : Covered x w τ A d n := by
  obtain ⟨P,Y,oldOrigin,oldCross,spaced⟩ := spacing
  rw [fields_eq_of_origins (oldOrigin.trans origin.symm) oldCross cross] at spaced
  exact ⟨fields Q X,spaced,stretch⟩

theorem locality_of_covers {y : Data} {w : SpineBack.Window} {I J : Inputs} {G : Finset Point}
    {L : List Point} {p : Plan} {scale : ℕ}
    (west : (w.cuts false).mid.map Loc.addr = p.left.vs.map Loc.addr)
    (east : (w.cuts true).mid.map Loc.addr = p.right.vs.map Loc.addr)
    {a b : Params → ℕ}
    (left : ∀ᶠ t in levels, Covered y w t (painted t J G) false (a t))
    (right : ∀ᶠ t in levels, Covered y w t (painted t J G) true (b t))
    (bound : ∀ᶠ t in levels, p.left.vs.length + p.right.vs.length + a t + b t ≤
      scale * (units I J L + w.sites.mid.length)) : Locality y w I J G L p scale := by
  refine ⟨west,east,?_⟩
  filter_upwards [left,right,bound] with t l r h
  exact ⟨a t,b t,l,r,h⟩

theorem locality_of_bounds {y : Data} {w : SpineBack.Window} {I J : Inputs} {G : Finset Point}
    {L : List Point} {p : Plan} {a b : ℕ}
    (west : (w.cuts false).mid.map Loc.addr = p.left.vs.map Loc.addr)
    (east : (w.cuts true).mid.map Loc.addr = p.right.vs.map Loc.addr)
    (left : ∀ᶠ t in levels, ∃ n, Covered y w t (painted t J G) false n ∧
      p.left.vs.length + n ≤ a * (units I J L + w.sites.mid.length))
    (right : ∀ᶠ t in levels, ∃ n, Covered y w t (painted t J G) true n ∧
      p.right.vs.length + n ≤ b * (units I J L + w.sites.mid.length)) :
    Locality y w I J G L p (a+b) := by
  refine ⟨west,east,?_⟩
  filter_upwards [left,right] with t ⟨n,l,hn⟩ ⟨m,r,hm⟩
  exact ⟨n,m,l,r,by rw [Nat.add_mul]; omega⟩

end DCH.Unified.Merger.PhysMergerFinal.CorrespBridge
