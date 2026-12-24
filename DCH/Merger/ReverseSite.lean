module

public import DCH.Merger.RepairCredit
public import DCH.Merger.ClippedSite
import Mathlib.Tactic

/-! Phase II. Reversing an inverted streak exchanges the two original
chains and therefore also exchanges the family of facing shortcuts. The
two alignments are still equality points, and the underlying inner records
can be obtained from the new inner chain itself. -/

@[expose] public section
noncomputable section
namespace DCH.Merger
open Set Overlay TreeSplitter
open scoped Classical

variable {S T U V : Finset Point} {H K : Finset Shortcut}

theorem EdgeEquality.height (e : EdgeEquality S T H) : e.point.2 = roof (UpperChain S) e.point.1 := by
  have edgeVal : e.point.2 = edgeHeight e.l e.r e.point.1 := by
    obtain ⟨a,b,_,_,sum,eq⟩ := e.along
    rw [←eq]
    change a*e.l.2+b*e.r.2 = edgeHeight e.l e.r (a*e.l.1+b*e.r.1)
    unfold edgeHeight edgeSlope
    field_simp [(sub_pos.mpr e.edge.2.2.1).ne']
    linear_combination e.l.1*e.r.2 * -sum + e.l.2*e.r.1 * sum
  have mem := closure_iff_roof.mp e.inner
  have inside : (e.point.1,roof (UpperChain S) e.point.1) ∈ upperClosure S := closure_iff_roof.mpr ⟨mem.1,le_rfl⟩
  exact mem.2.antisymm ((upperEdge_support e.edge _ inside).trans_eq edgeVal.symm)

theorem EdgeEquality.front (e : EdgeEquality S T H) : e.point ∈ upperHull S :=
  (upperHull_iff_graph_or_ray _).mpr (.inl ((graph_roof (upperChain_increasing S) _).mpr
    ⟨(closure_iff_roof.mp e.inner).1,e.height⟩))

theorem front_unchanged {q : Point} (cuts : ∀ h ∈ H, h.Local (upperClosure S) (upperClosure T))
    (inner : q ∈ upperClosure S) : q ∈ frontier (clippedRegion (upperClosure T) H) ↔ q ∈ upperHull T := by
  have h := clipped_classification cuts inner
  have closed : IsClosed (clippedRegion (upperClosure T) H) := (isClosed_upperClosure T).inter
    (isClosed_iInter fun s => isClosed_iInter fun _ => s.halfplane_closed)
  simp only [upperHull,frontier,closed.closure_eq,(isClosed_upperClosure T).closure_eq,mem_sdiff,h.1,h.2]

theorem EdgeEquality.exchange {lo hi} (e : EdgeEquality S T H)
    (cuts : ∀ h ∈ H, h.Local (upperClosure S) (upperClosure T))
    (revCuts : ∀ k ∈ K, k.Local (upperClosure T) (upperClosure S))
    (model : RoofSite T S V K lo hi) (range : e.point.1 ∈ Icc lo hi)
    (innerT : InnerSpan (UpperChain T) e.point.1) :
    ∃ r : EdgeEquality T S K, r.point = e.point := by
  have frontT := (front_unchanged cuts e.inner).mp e.facing
  have memT := (isClosed_upperClosure T).closure_eq ▸ frontT.1
  have heightT : e.point.2 = roof (UpperChain T) e.point.1 :=
    (closure_iff_roof.mp memT).2.antisymm (le_of_not_gt (fun lt => frontT.2 (interior_iff_roof.mpr ⟨innerT,lt⟩)))
  have frontS := (front_unchanged revCuts memT).mpr e.front
  exact model.equality_record ⟨range,heightT,model.frontier_height frontS range⟩

/-- Strict inversion on a forward site makes each point of the facing
roof strictly internal to the reverse clipped region. -/
theorem reverse_polarity {lo hi x : ℝ} (forward : RoofSite S T U H lo hi) (reverse : RoofSite T S V K lo hi)
    (cuts : ∀ h ∈ H, h.Local (upperClosure S) (upperClosure T))
    (revCuts : ∀ k ∈ K, k.Local (upperClosure T) (upperClosure S))
    (spanS : InnerSpan (UpperChain S) x) (range : x ∈ Icc lo hi)
    (above : roof (UpperChain U) x < roof (UpperChain S) x) :
    roof (UpperChain T) x < roof (UpperChain V) x := by
  let p : Point := (x,roof (UpperChain S) x)
  let q : Point := (x,roof (UpperChain T) x)
  have mS : p ∈ upperClosure S := closure_iff_roof.mpr ⟨forward.innerSpan _ range,le_rfl⟩
  have mT : q ∈ upperClosure T := closure_iff_roof.mpr ⟨reverse.innerSpan _ range,le_rfl⟩
  have lower : roof (UpperChain T) x < roof (UpperChain S) x := by
    apply lt_of_not_ge
    intro le
    have yes := (clipped_classification cuts mS).1.mpr (closure_iff_roof.mpr ⟨reverse.innerSpan _ range,le⟩)
    rw [←forward.clipped] at yes
    exact above.not_ge (closure_iff_roof.mp yes).2
  have inside := (clipped_classification revCuts mT).2.mpr (interior_iff_roof.mpr ⟨spanS,lower⟩)
  rw [←reverse.clipped] at inside
  exact (interior_iff_roof.mp inside).2

def siteKeys (S : Finset Point) (p q : Point) : List ℝ :=
  ((UpperChain S).map Prod.fst).filter (fun z => decide (z ∈ Icc p.1 q.1))

theorem siteKeys_sorted (S : Finset Point) (p q : Point) : (siteKeys S p q).Pairwise (· < ·) :=
  (((List.pairwise_map ..).mpr (upperChain_increasing S))).sublist List.filter_sublist

def chainRecord (S : Finset Point) (fallback : SiteInput S) (x : ℝ) : SiteInput S :=
  if h : ∃ v ∈ upperVertices S, v.1=x then
    ⟨h.choose,(VertexRays.exists_at h.choose_spec.1).some⟩ else fallback

theorem siteKeys_rows (fallback : SiteInput S) (p q : Point) : SiteRows (chainRecord S fallback) p q (siteKeys S p q) := by
  refine ⟨siteKeys_sorted ..,?_,?_,?_⟩
  · intro x hx
    obtain ⟨v,mem,eq⟩ := List.mem_map.mp (List.mem_filter.mp hx).1
    have h : ∃ v ∈ upperVertices S, v.1=x := ⟨v,mem_upperChain.mp mem,eq⟩
    simpa only [chainRecord,h,↓reduceDIte] using h.choose_spec.2
  · intro x hx; simpa using (List.mem_filter.mp hx).2
  · intro v hv range
    exact List.mem_filter.mpr ⟨List.mem_map.mpr ⟨v,mem_upperChain.mpr hv,rfl⟩,by simpa using range⟩

theorem Band.Tiles.in_range {l r : ℝ} {bs : List (Band S T H)} (h : Band.Tiles l r bs) :
    l ≤ r ∧ ∀ b ∈ bs, l ≤ b.lo ∧ b.lo < b.hi ∧ b.hi ≤ r := by
  induction bs generalizing l with
  | nil => exact ⟨(show l=r from h).le,by simp⟩
  | cons b bs ih =>
    obtain ⟨eq,ord,tail⟩ := h
    obtain ⟨endp,bounds⟩ := ih tail
    subst l
    refine ⟨ord.le.trans endp,?_⟩
    intro a ha
    rcases List.mem_cons.mp ha with rfl|rest
    · exact ⟨le_rfl,ord,endp⟩
    · obtain ⟨ll,lr,rr⟩ := bounds a rest
      exact ⟨ord.le.trans ll,lr,rr⟩

/-- Perform ordinary refinement on the genuinely reversed inputs. Its
output is a tiling entirely by slab certificates of the new polarity. -/
theorem reverse_streak (e f : EdgeEquality S T H) (width : e.point.1 < f.point.1)
    (forward : RoofSite S T U H e.point.1 f.point.1) (reverse : RoofSite T S V K e.point.1 f.point.1)
    (cuts : ∀ h ∈ H, h.Local (upperClosure S) (upperClosure T))
    (revCuts : ∀ k ∈ K, k.Local (upperClosure T) (upperClosure S))
    (spans : ∀ x ∈ Icc e.point.1 f.point.1, InnerSpan (UpperChain S) x ∧ InnerSpan (UpperChain T) x)
    (above : ∀ x ∈ Ioo e.point.1 f.point.1, roof (UpperChain U) x < roof (UpperChain S) x)
    (W : EdgeWindows T V) :
    ∃ (a b : EdgeEquality T S K) (d : SiteInput T),
      a.point = e.point ∧ b.point = f.point ∧
      ∃ bs n, let s := ofList (siteKeys T a.point b.point) (siteKeys_sorted ..)
        PhaseRun (chainRecord T d) W (.equality a) (.equality b) s.items (close s) bs n ∧
        Band.Tiles e.point.1 f.point.1 bs ∧ ∀ z ∈ bs, ∃ l r, z = .normal l r ∧
          Nonempty (SlabWitness T S K l.toRight r.toLeft) := by
  obtain ⟨a,ha⟩ := e.exchange cuts revCuts reverse ⟨le_rfl,width.le⟩ (spans _ ⟨le_rfl,width.le⟩).2
  obtain ⟨b,hb⟩ := f.exchange cuts revCuts reverse ⟨width.le,le_rfl⟩ (spans _ ⟨width.le,le_rfl⟩).2
  let d : SiteInput T := ⟨a.l,(VertexRays.exists_at a.edge.1).some⟩
  let s := ofList (siteKeys T a.point b.point) (siteKeys_sorted ..)
  have rows : SiteRows (chainRecord T d) a.point b.point s.items := by
    simpa only [s,ofList_items] using siteKeys_rows d a.point b.point
  obtain ⟨colors,bits⟩ := SiteEnd.bits_exist (SiteEnd.equality a) (.equality b) rows
  have model : RoofSite T S V K a.point.1 b.point.1 := by rwa [ha,hb]
  obtain ⟨bs,n,run⟩ := refinePhase W (.equality a) (.equality b) s.items (close s) rows
    (.inr ⟨by simpa only [SiteEnd.point,ha,hb] using width,trivial⟩) model colors bits (TreeSplitter_close_shrinks s _)
  obtain ⟨tiles,sound⟩ := run.certificate model
  change Band.Tiles a.point.1 b.point.1 bs at tiles
  rw [ha,hb] at tiles
  refine ⟨a,b,d,ha,hb,bs,n,run,tiles,?_⟩
  intro z mem
  have geom := sound z mem
  cases z with
  | normal l r => exact ⟨l,r,rfl,geom.1⟩
  | inverted l r =>
    obtain ⟨left,ord,right⟩ := tiles.in_range.2 _ mem
    change e.point.1 ≤ l.point.1 at left
    change l.point.1 < r.point.1 at ord
    change r.point.1 ≤ f.point.1 at right
    let x := (l.point.1+r.point.1)/2
    have mid : x ∈ Ioo l.point.1 r.point.1 := ⟨by dsimp [x]; linarith,by dsimp [x]; linarith⟩
    have inSite : x ∈ Ioo e.point.1 f.point.1 := ⟨left.trans_lt mid.1,mid.2.trans_le right⟩
    have normal := reverse_polarity forward reverse cuts revCuts (spans _ (Ioo_subset_Icc_self inSite)).1
      (Ioo_subset_Icc_self inSite) (above x inSite)
    exact ((geom x mid).not_gt normal).elim

end DCH.Merger
