module
public import DCH.Unified.Merger.DisjointCoreBack.Bands
public import DCH.Unified.Merger.DisjointCoreBack.GapSpacing
public import DCH.Unified.Merger.DisjointCoreCreate.CutHeight
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreBack
open DCH.Merger DisjointCore PerturbCmp Historical GuardIndex Overlay Set
open MergerBands SymbolicCreate Filter
open scoped Classical

variable {w : Renew.Window} {x old : Data} {t : Params} {I J : Inputs} {b : Bool}

/-- A band renews the cuts opposite the archive that supplied its gaps.
Only exterior geometry and gap endpoints are required from the splice. -/
def Band.Coverage (a : Band w x t J b) (old : Data) (I : Inputs) : Prop :=
  let S := (J.side (!b)).toFinset
  let T := (J.side b).toFinset
  let U := (I.side (!b)).toFinset
  let V := (I.side b).toFinset
  let N := x.family t b
  let K := old.family t b
  externalCuts t a.exterior ⊆ K ∧ a.prior ⊆ K ∧
  (∀ g ∈ a.gaps, ∀ k ∈ externalCuts t a.exterior,
    Disjoint g.slab (k.extent (upperClosure T))) ∧
  ∃ (Q : Finset (PointCertificate S T N)) (X : Finset (EdgeEquality S T N)),
    Q.image PointCertificate.origin =
      archiveOrigins t ((x.archive (!b)).filter fun z => z.owner.isNone) ∧
    (∀ e : EdgeEquality S T N, e.point ∈ X.image EdgeEquality.point) ∧
    ∀ (P : Finset (PointCertificate U V K)) (Y : Finset (EdgeEquality U V K)),
      P.image PointCertificate.origin =
        archiveOrigins t ((old.archive (!b)).filter fun z => z.owner.isNone) →
      (∀ e : EdgeEquality U V K, e.point ∈ Y.image EdgeEquality.point) →
      GapFrame V T K N (fields P Y) (fields Q X) (forwardZone U V K) (forwardZone S T N) a.gaps

private theorem local_vertex {T : Finset Point} {L R : Finset Shortcut} {p : Point}
    (hit : p ∈ ClippedChain T (L ∪ R))
    (away : ∀ k ∈ L, p.1 ∉ k.extent (upperClosure T)) : p ∈ ClippedChain T R := by
  have eq : clippedRegion (clippedRegion (upperClosure T) R) L =
      clippedRegion (upperClosure T) (L ∪ R) := by
    ext q
    simp only [mem_clippedRegion,Finset.mem_union]
    grind
  refine extreme_of_strict_cuts (H:=L) (convex_clippedRegion (convex_upperClosure T) R)
    (by rw [eq]; exact hit) ?_
  intro k mk
  by_contra! h
  obtain ⟨q,le,m⟩ := (mem_clippedRegion.mp hit.1).1
  exact away k mk ⟨q,h.trans le,m⟩

theorem Band.spaced (a : Band w x t J b) (sound : w.Sound t)
    (prior : Certificate t I old) (cover : a.Coverage old I) :
    ArchiveSpacing t (J.side (!b)).toFinset (J.side b).toFinset (x.family t b)
      ((x.archive (!b)).filter fun z => z.owner.isNone) := by
  obtain ⟨_,_,away,Q,X,origins,cross,frame⟩ := cover
  have before := (prior.directions (!b)).spaced
  rw [Bool.not_not] at before
  obtain ⟨P,Y,prev,all_,gap⟩ := before
  obtain ⟨_,_,sym,renew,_,apart,_⟩ := sound a.gs a.gaps a.dg a.dm a.guards a.windows
    a.extents a.markers a.order a.sorted a.bounds a.localRun a.active a.disjoint a.outside
  rw [renew] at apart
  refine ⟨Q,X,origins,cross,(frame P Y prev all_).spacing gap apart
    (fun g m p n => a.outside g m p (List.mem_toFinset.mp n)) ?_⟩
  intro g m p hit inside
  rw [a.family] at hit
  rw [← renew,← sym]
  exact local_vertex hit fun k n => Set.disjoint_left.mp (away g m k n) inside

structure Renewal (p : Plan) (old x : Data) (I J : Inputs) (t : Params) : Prop where
  legal : I.Legal
  shrink : ∀ b, upperClosure (J.side b).toFinset ⊆ upperClosure (I.side b).toFinset
  bands : ∀ b, ∃ a : Band (p.band b) x t J b, a.Coverage old I

theorem Renewal.strictLocal {p : Plan} (a : Renewal p old x I J t)
    (prior : Certificate t I old) (sound : ∀ b, (p.band b).Sound t) (b : Bool)
    (k : Shortcut) (mk : k ∈ x.family t b) :
    StrictLocal k (J.side (!b)).toFinset (J.side b).toFinset := by
  obtain ⟨band,cover⟩ := a.bands b
  have previous (m : k ∈ old.family t b) : StrictLocal k (J.side (!b)).toFinset (J.side b).toFinset :=
    ((prior.directions b).strictLocal k m).shrink (a.shrink (!b)) (a.shrink b)
      (fun _ hp => mem_upperChain.mp (a.legal.side_canonical b ▸ List.mem_toFinset.mp hp))
  rw [band.family] at mk
  rcases Finset.mem_union.mp mk with ext | local_
  · exact previous (cover.1 ext)
  obtain ⟨_,_,sym,renew,valid,_,_⟩ := sound b band.gs band.gaps band.dg band.dm band.guards band.windows
    band.extents band.markers band.order band.sorted band.bounds band.localRun band.active band.disjoint band.outside
  rw [Renew.Window.result,sym] at local_
  have active := valid k local_
  rw [renew,MarkerGap.renewed] at local_
  rcases Finset.mem_union.mp local_ with kept | fresh
  · exact previous (cover.2.1 (Finset.mem_filter.mp kept).1)
  obtain ⟨gap,mg,hit⟩ := Finset.mem_biUnion.mp fresh
  have eq := Option.mem_toFinset.mp hit
  have spec := MarkerGap.guardedCut_spec gap ((p.band b).markers.map (·.eval t)).toFinset
    (fun q mq => band.outside gap (List.mem_toFinset.mp mg) q (List.mem_toFinset.mp mq))
  dsimp only at spec
  rw [eq] at spec
  exact DisjointCoreCreate.Cuts.strictLocal_of_vertices
    (MarkerGap.mem_vertices.mp (List.mem_filter.mp spec.1.left).1).1
    (MarkerGap.mem_vertices.mp (List.mem_filter.mp spec.1.right).1).1 active.1 active.2

theorem Renewal.directions {p : Plan} (a : Renewal p old x I J t)
    (prior : Certificate t I old) (sound : ∀ b, (p.band b).Sound t) (b : Bool) :
    DisjointCoreCreate.CutFacts x J t b ∧
    ArchiveSpacing t (J.side b).toFinset (J.side (!b)).toFinset (x.family t (!b))
      ((x.archive b).filter fun z => z.owner.isNone) := by
  obtain ⟨band,_⟩ := a.bands b
  obtain ⟨other,cover⟩ := a.bands (!b)
  have spaced := other.spaced (sound _) prior cover
  rw [Bool.not_not] at spaced
  exact ⟨band.facts (sound b),spaced⟩

end DCH.Unified.Merger.DisjointCoreBack
