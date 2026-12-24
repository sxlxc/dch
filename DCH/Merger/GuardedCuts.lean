module

public import DCH.Merger.Aggressive
public import DCH.Merger.FaceCover
import Mathlib.Tactic

/-! # Replacing obsolete cuts while preserving the cuts linked to markers

A retained shortcut carries a protected marker outside each open gap. The
extreme eligible inputs in a gap therefore span no retained cut, even when
the defining points of an old shortcut have been deleted.
-/

@[expose] public section
noncomputable section
namespace DCH.MarkerGap
open Set
open scoped Classical
variable {S T : Finset Point} {H M : Finset Shortcut}

def guarded (T : Finset Point) (H : Finset Shortcut) (E : Finset Point) : Finset Shortcut :=
  H.filter (fun s => ∃ q ∈ E, q.1 ∈ s.extent (upperClosure T))

def eligible (m : MarkerGap S T H) (R : Finset Shortcut) :=
  m.vertices.filter fun p => decide (∀ k ∈ R, p.1 ∉ k.extent (upperClosure T))

def guardedCut (m : MarkerGap S T H) (R : Finset Shortcut) := cutRun (m.eligible R)

private theorem eligible_iff {m : MarkerGap S T H} {R : Finset Shortcut} {p : Point} :
    p ∈ m.eligible R ↔ (p ∈ upperVertices T ∧ p.1 ∈ m.slab) ∧ ∀ k ∈ R, p.1 ∉ k.extent (upperClosure T) := by
  simp [eligible]

theorem extent_ord (k : Shortcut) :
    (k.extent (upperClosure T)).OrdConnected := by
  have same : k.extent (upperClosure T) =
      lineDomain (upperClosure T) (edgeSlope k.left k.right) (k.left.2-edgeSlope k.left k.right*k.left.1) := by
    ext x
    change (x,k.height x) ∈ upperClosure T ↔ _
    rw [k.height_as_affine]
    rfl
  rw [same]
  exact (lineDomain_convex (convex_upperClosure T) _ _).ordConnected

/-- Every retained old extent misses the entire new chord between the extreme
eligible inputs. Its active cutting points may have moved since creation. -/
theorem guardedCut_spec (m : MarkerGap S T H) (E : Finset Point)
    (outside : ∀ q ∈ E, q.1 ∉ m.slab) :
    let R := guarded T H E
    match m.guardedCut R with
    | none => (m.eligible R).length ≤ 2
    | some h => Defines (m.eligible R) h ∧ h.effective T ∧
      h.Local (upperClosure S) (upperClosure T) ∧ h.extent (upperClosure T) ⊆ m.slab ∧
      ∀ k ∈ R, Disjoint (h.extent (upperClosure T)) (k.extent (upperClosure T)) := by
  let R := guarded T H E
  have ord : (m.eligible R).Pairwise (fun a b => a.1 < b.1) :=
    ((upperChain_increasing T).filter _).filter _
  have props := cutRun_bounds _ ord
  change (match m.guardedCut R with | none => _ | some h => _) at props ⊢
  cases eq : m.guardedCut R with
  | none => rwa [eq] at props
  | some h =>
    rw [eq] at props
    have left := eligible_iff.mp props.left
    have right := eligible_iff.mp props.right
    obtain ⟨b,hb,bl,br⟩ := props.middle
    have eff := h.effective_of_between (upperVertices_subset _ left.1.1)
      (upperVertices_subset _ right.1.1) (eligible_iff.mp hb).1.1 bl br
    have extent := h.extent_of_vertices left.1.1 right.1.1
    refine ⟨props,eff,h.in_certified_slab m.witness left.1.1 right.1.1 left.1.2.1 right.1.2.2,?_,?_⟩
    · rw [extent]
      exact fun _ hx => ⟨left.1.2.1.trans_le hx.1,hx.2.trans_lt right.1.2.2⟩
    · intro k hk
      obtain ⟨_,q,hq,hit⟩ := Finset.mem_filter.mp hk
      apply Set.disjoint_left.mpr
      intro x hx hkx
      rw [extent] at hx
      rcases le_or_gt q.1 m.lo.1 with ql | ql
      · exact left.2 k hk ((extent_ord k).out hit hkx ⟨ql.trans left.1.2.1.le,hx.1⟩)
      · have qr : m.hi.1 ≤ q.1 := le_of_not_gt (fun lt => outside q hq ⟨ql,lt⟩)
        exact right.2 k hk ((extent_ord k).out hkx hit ⟨hx.2,right.1.2.2.le.trans qr⟩)

def renewed (G : Finset (MarkerGap S T H)) (E : Finset Point) : Finset Shortcut :=
  let R := guarded T H E
  R ∪ G.biUnion (fun m => (m.guardedCut R).toFinset)

theorem renewed_valid (G : Finset (MarkerGap S T H)) (E : Finset Point)
    (old : ∀ s ∈ H, s.effective T ∧ s.Local (upperClosure S) (upperClosure T))
    (disj : (H : Set Shortcut).PairwiseDisjoint (fun h => h.extent (upperClosure T)))
    (gaps : (G : Set (MarkerGap S T H)).PairwiseDisjoint slab)
    (outside : ∀ m ∈ G, ∀ q ∈ E, q.1 ∉ m.slab) :
    (∀ s ∈ renewed G E, s.effective T ∧ s.Local (upperClosure S) (upperClosure T)) ∧
    (renewed G E : Set Shortcut).PairwiseDisjoint (fun h => h.extent (upperClosure T)) := by
  let R := guarded T H E
  let N := G.biUnion (fun m => (m.guardedCut R).toFinset)
  have fresh {h : Shortcut} (hn : h ∈ N) :
      ∃ m ∈ G, m.guardedCut R = some h ∧ h.effective T ∧ h.Local (upperClosure S) (upperClosure T) ∧
        h.extent (upperClosure T) ⊆ m.slab ∧ ∀ s ∈ R, Disjoint (h.extent (upperClosure T)) (s.extent (upperClosure T)) := by
    obtain ⟨m,hm,eq⟩ := Finset.mem_biUnion.mp hn
    have he : m.guardedCut R = some h := by simpa using eq
    have facts := guardedCut_spec m E (outside _ hm)
    change (match m.guardedCut R with | none => _ | some _ => _) at facts
    rw [he] at facts
    exact ⟨m,hm,he,facts.2⟩
  have orig {s : Shortcut} (hs : s ∈ R) : s ∈ H := (Finset.mem_filter.mp hs).1
  constructor
  · intro s hs
    rcases Finset.mem_union.mp hs with guard | new
    · exact old _ (orig guard)
    · obtain ⟨_,_,_,eff,loc,_⟩ := fresh new
      exact ⟨eff,loc⟩
  · intro h hh k hk ne
    rcases Finset.mem_union.mp hh with a | a <;> rcases Finset.mem_union.mp hk with b | b
    · exact disj (orig a) (orig b) ne
    · obtain ⟨_,_,_,_,_,_,sep⟩ := fresh b
      exact (sep _ a).symm
    · obtain ⟨_,_,_,_,_,_,sep⟩ := fresh a
      exact sep _ b
    · obtain ⟨m,hm,eq,_,_,sub,_⟩ := fresh a
      obtain ⟨n,hn,eq',_,_,sub',_⟩ := fresh b
      exact (gaps hm hn (fun same => ne (Option.some.inj (eq.symm.trans (same ▸ eq'))))).mono sub sub'

/-- Removing the old shortcuts that carry no marker preserves every old
frontier point in a marked column. Strict clearance from the removed lines
gives an open neighborhood at that point. -/
theorem guarded_frontier {E : Finset Point} {p : Point} (hm : p ∈ E)
    (hp : p ∈ frontier (clippedRegion (upperClosure T) H)) :
    p ∈ frontier (clippedRegion (upperClosure T) (guarded T H E)) := by
  let R := guarded T H E
  have cl : IsClosed (clippedRegion (upperClosure T) H) := (isClosed_upperClosure T).inter
    (isClosed_iInter fun k => isClosed_iInter fun _ => k.halfplane_closed)
  have orig := mem_clippedRegion.mp (cl.closure_eq ▸ hp.1)
  have strict (s : Shortcut) (hs : s ∈ H \ R) : p.2 < s.height p.1 := by
    obtain ⟨old,ng⟩ := Finset.mem_sdiff.mp hs
    apply lt_of_le_of_ne (orig.2 s old)
    intro eq
    apply ng
    apply Finset.mem_filter.mpr
    refine ⟨old,p,hm,?_⟩
    change (p.1,s.height p.1) ∈ upperClosure T
    rw [← eq]
    exact orig.1
  have incl : p ∈ clippedRegion (upperClosure T) R :=
    mem_clippedRegion.mpr ⟨orig.1,fun s hs => orig.2 s (Finset.mem_filter.mp hs).1⟩
  refine ⟨subset_closure incl,?_⟩
  intro inside
  let V := ⋂ s ∈ H \ R, {q : Point | q.2 < s.height q.1}
  have hopen : IsOpen V := isOpen_biInter_finset (fun s _ =>
    isOpen_lt continuous_snd (s.continuous_height.comp continuous_fst))
  apply hp.2
  apply mem_interior.mpr
  refine ⟨interior (clippedRegion (upperClosure T) R) ∩ V,?_,isOpen_interior.inter hopen,
    inside,mem_iInter₂.mpr strict⟩
  intro q hq
  obtain ⟨cq,surv⟩ := mem_clippedRegion.mp (interior_subset hq.1)
  refine mem_clippedRegion.mpr ⟨cq,?_⟩
  intro s hs
  by_cases kept : s ∈ R
  · exact surv _ kept
  · exact (show q.2 < s.height q.1 from mem_iInter₂.mp hq.2 s (Finset.mem_sdiff.mpr ⟨hs,kept⟩)).le

/-- The full shortcut renewal, including deletion of obsolete edges,
preserves each protected ray intersection or equality marker. -/
theorem renewed_frontier (G : Finset (MarkerGap S T H)) (E : Finset Point)
    (outside : ∀ m ∈ G, ∀ q ∈ E, q.1 ∉ m.slab) {p : Point} (hm : p ∈ E)
    (hp : p ∈ frontier (clippedRegion (upperClosure T) H)) :
    p ∈ frontier (clippedRegion (upperClosure T) (renewed G E)) := by
  let R := guarded T H E
  have held := guarded_frontier hm hp
  have cl : IsClosed (clippedRegion (upperClosure T) R) := (isClosed_upperClosure T).inter
    (isClosed_iInter fun k => isClosed_iInter fun _ => k.halfplane_closed)
  have old := mem_clippedRegion.mp (cl.closure_eq ▸ held.1)
  have sub : clippedRegion (upperClosure T) (renewed G E) ⊆ clippedRegion (upperClosure T) R := by
    intro q hq
    obtain ⟨h,surv⟩ := mem_clippedRegion.mp hq
    exact mem_clippedRegion.mpr ⟨h,fun k hk => surv _ (Finset.mem_union_left _ hk)⟩
  refine ⟨subset_closure (mem_clippedRegion.mpr ⟨old.1,?_⟩),fun i => held.2 (interior_mono sub i)⟩
  intro s hs
  rcases Finset.mem_union.mp hs with guard | new
  · exact old.2 _ guard
  obtain ⟨m,mg,he⟩ := Finset.mem_biUnion.mp new
  have eq : m.guardedCut R = some s := by simpa using he
  have cert := guardedCut_spec m E (outside m mg)
  change (match m.guardedCut R with | none => _ | some _ => _) at cert
  rw [eq] at cert
  by_contra! above
  have act : p.1 ∈ s.extent (upperClosure T) := by
    obtain ⟨y,hy,yin⟩ := old.1
    exact ⟨y,above.le.trans hy,yin⟩
  exact outside m mg _ hm (cert.2.2.2.1 act)

theorem renewed_maximal (G : Finset (MarkerGap S T H)) (E : Finset Point)
    (old : ∀ s ∈ H, s.effective T ∧ s.Local (upperClosure S) (upperClosure T))
    (disj : (H : Set Shortcut).PairwiseDisjoint (fun h => h.extent (upperClosure T)))
    (gaps : (G : Set (MarkerGap S T H)).PairwiseDisjoint slab)
    (outside : ∀ m ∈ G, ∀ q ∈ E, q.1 ∉ m.slab)
    {Q : Finset (PointCertificate S T H)} (maximal : PointCertificate.Maximal Q)
    (marks : ∀ c ∈ Q, c.left ∈ E ∧ c.right ∈ E) :
    ∃ keep : {c // c ∈ Q} → PointCertificate S T (renewed G E),
      (∀ c, (keep c).origin = c.val.origin ∧ (keep c).left = c.val.left ∧ (keep c).right = c.val.right) ∧
      PointCertificate.Maximal (Q.attach.image keep) := by
  have repaired := (renewed_valid G E old disj gaps outside).1
  have eligible {p : Point} (hp : p ∈ upperClosure S) :
      p ∈ interior (clippedRegion (upperClosure T) H) ↔ p ∈ interior (clippedRegion (upperClosure T) (renewed G E)) :=
    ((clipped_classification (fun k hk => (old k hk).2) hp).2).trans
      (clipped_classification (fun k hk => (repaired k hk).2) hp).2.symm
  let keep (j : {c // c ∈ Q}) : PointCertificate S T (renewed G E) :=
    j.val.withExits ((eligible j.val.rays.vertex.1).mp j.val.inside)
      (renewed_frontier G E outside (marks _ j.property).1 j.val.leftExit)
      (renewed_frontier G E outside (marks _ j.property).2 j.val.rightExit)
  exact ⟨keep,fun _ => ⟨rfl,rfl,rfl⟩,PointCertificate.maximal_of_retained maximal
    (fun c => (eligible c.rays.vertex.1).mpr c.inside) keep (fun _ => rfl) (fun _ => rfl)⟩

end DCH.MarkerGap
