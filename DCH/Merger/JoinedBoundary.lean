module

public import DCH.Merger.JoinedRows
public import DCH.Merger.JoinedQuery
import Mathlib.Tactic

/-! Reestablish a joined reverse streak from the two previously retained
boundary cells and the physical packet. The all-reversed Phase-I fragment
and the prior certificates determine the input and colors of the special
join, including when an endpoint of the packet was itself selected. -/

@[expose] public section
noncomputable section
namespace DCH.Merger
open Set Overlay OracleArray TreeSplitter
open scoped Classical
variable {V T S : Finset Point} {G K : Finset Shortcut} {table : CandidateTable V}
local notation "Old" => PointCertificate V S K
local notation "New" => PointCertificate T S K
local notation "Eq_" => EdgeEquality V S K
local notation "D" => discretize S K
local notation "U" => discretize T G

theorem closedPart_keys (Q : Finset Point) (p q : Point) :
    (closedPart (UpperChain Q) p.1 q.1).map Prod.fst=siteKeys Q p q := by
  exact (List.filter_map (f:=Prod.fst) (p:=fun x : ℝ => decide (x∈Icc p.1 q.1)) (l:=UpperChain Q)).symm

theorem Archived.bandSound {a b : SiteEnd V S K} (saved : Archived table a b)
    (old : RoofSite V S D K a.point.1 b.point.1) :
    ∀ x∈Icc a.point.1 b.point.1, roof (UpperChain V) x≤roof (UpperChain D) x := by
  obtain ⟨rows,ord,bits,covered⟩ := saved.valid
  have witness := SiteEnd.covered_gap a b ord (rows.search_covered bits covered)
  exact fun x hx => old.normal_polarity witness.some hx

/-- A cached old open splitter exposes the same sequence of keys as the
already archived row slice. Its stored endpoint-node cardinality agrees
with the old splitter potential. -/
structure OpenBoundary {a b : SiteEnd V S K} (saved : Archived table a b) where
  block : Open ℝ
  records : block.items=saved.saved.rows.items.map (fun row => row.p.1)

theorem OpenBoundary.keys {a b : SiteEnd V S K} {saved : Archived table a b} (open_ : OpenBoundary saved) :
    open_.block.items=siteKeys V a.point b.point := by
  have eq := (closedPart_keys V a.point b.point)
  rw [←saved.valid.1.points,List.map_map] at eq
  exact open_.records.trans eq

theorem OpenBoundary.size {a b : SiteEnd V S K} {saved : Archived table a b} (open_ : OpenBoundary saved) :
    open_.block.ends.size=saved.saved.rows.size := by
  have eq := congrArg List.length open_.records
  rw [List.length_map,Slice.length_items] at eq
  exact open_.block.ends.size_ok.trans eq

def OpenBoundary.build {a b : SiteEnd V S K} (saved : Archived table a b) : OpenBoundary saved :=
  let rows := saved.saved.rows.items.map (fun row => row.p.1)
  let h : rows.Pairwise (· < ·) := List.pairwise_map.mpr saved.valid.1.ordered
  ⟨ofList rows h,ofList_items ..⟩

theorem joined_inside
    (p q : Old) (e f : Eq_) (L : Archived table (.selected p) (.equality e)) (R : Archived table (.equality f) (.selected q))
    (ord : e.point.1<f.point.1)
    (former : RoofSite V S D K p.origin.1 q.origin.1) (reverse : RoofSite T S D K p.origin.1 q.origin.1)
    (forward : RoofSite S T U G e.point.1 f.point.1)
    (localCuts : ∀ h∈G, h.Local (upperClosure S) (upperClosure T)) (revCuts : ∀ k∈K, k.Local (upperClosure T) (upperClosure S))
    (shrunk : upperClosure T⊆upperClosure V)
    (frag : (SiteBand.reversed (S:=S) (T:=T) (H:=G) (.cut e.point.1) (.cut f.point.1)).Sound U) :
    ∀ z∈upperVertices T, z.1∈Icc p.origin.1 q.origin.1 → z∈interior (clippedRegion (upperClosure S) K) := by
  have pe : p.origin.1<e.point.1 := L.valid.2.1.1
  have fq : f.point.1<q.origin.1 := R.valid.2.1.1
  have pre := L.bandSound (former.restrict le_rfl (ord.trans fq).le)
  have post := R.bandSound (former.restrict (pe.trans ord).le le_rfl)
  intro z mem range
  have prior := (closure_iff_roof.mp (shrunk mem.1)).2
  have y := RoofSite.vertex_height mem
  rcases reverse.invert_or_select mem range with inside|above
  · exact inside
  exfalso
  by_cases left : z.1≤e.point.1
  · exact above.not_ge (y.symm.le.trans (prior.trans (pre z.1 ⟨range.1,left⟩)))
  by_cases right : f.point.1≤z.1
  · exact above.not_ge (y.symm.le.trans (prior.trans (post z.1 ⟨right,range.2⟩)))
  have mid : z.1∈Ioo e.point.1 f.point.1 := ⟨lt_of_not_ge left,lt_of_not_ge right⟩
  exact above.asymm (reverse_polarity forward (reverse.restrict pe.le fq.le) localCuts revCuts
    ((discretize_innerSpan (T:=S) (H:=K) z.1).mp (reverse.outerSpan _ range)) (Ioo_subset_Icc_self mid) (frag.2.2 z.1 mid))

/-- Both new endpoint certificates, every candidate key in the joined
splitter, its first protected query, and the separated tangent gaps follow
from the old retained buffers and the fully reversed middle fragment. -/
theorem joined_boundaries {v : SpliceView} (edit : v.Valid V T) {l r : Point} (left : v.leftEnd=some l) (right : v.rightEnd=some r)
    (p q : Old) (e f : Eq_) (L : Archived table (.selected p) (.equality e)) (R : Archived table (.equality f) (.selected q))
    (lo : OpenBoundary L) (hi : OpenBoundary R)
    (leftHit : e.point.1∈Ioo l.1 v.old.1) (rightHit : f.point.1∈Ioo v.old.1 r.1)
    (former : RoofSite V S D K p.origin.1 q.origin.1) (reverse : RoofSite T S D K p.origin.1 q.origin.1)
    (forward : RoofSite S T U G e.point.1 f.point.1)
    (localCuts : ∀ h∈G, h.Local (upperClosure S) (upperClosure T)) (revCuts : ∀ k∈K, k.Local (upperClosure T) (upperClosure S))
    (shrunk : upperClosure T⊆upperClosure V)
    (frag : (SiteBand.reversed (S:=S) (T:=T) (H:=G) (.cut e.point.1) (.cut f.point.1)).Sound U) :
    ∃ (a b : New) (d : SiteInput T) (added : List New) (calls : ℕ),
      a.origin=p.origin ∧ b.origin=q.origin ∧
      let M := v.fresh.map Prod.fst
      let xs := lo.block.items++M++hi.block.items
      xs=siteKeys T a.origin b.origin ∧
      Refines (chainRecord T d) a b xs (TreeSplitter.join lo.block hi.block M) added calls ∧ calls=2*added.length+1 ∧
      (a::(added++[b])).IsChain (fun u w => u.right.1<w.left.1 ∧ Nonempty (TangentGap u w)) := by
  have pe : p.origin.1<e.point.1 := L.valid.2.1.1
  have fq : f.point.1<q.origin.1 := R.valid.2.1.1
  have gap := leftHit.2.trans rightHit.1
  have pl := edit.left_target_covers left p.rays.vertex (pe.trans leftHit.2)
  have rq := edit.right_target_covers right q.rays.vertex (rightHit.1.trans fq)
  have parts := edit.join_parts left right p.origin.1 e.point.1 f.point.1 q.origin.1 pl leftHit.1 leftHit.2 rightHit.1 rightHit.2 rq
  let M := v.fresh.map Prod.fst
  let xs := lo.block.items++M++hi.block.items
  have keys : xs=siteKeys T p.origin q.origin := by
    have eq := congrArg (List.map Prod.fst) parts
    simp only [List.map_append,closedPart_keys] at eq
    exact (show xs=siteKeys V p.origin e.point++M++siteKeys V f.point q.origin from by
      dsimp only [xs]; rw [lo.keys,hi.keys]; rfl).trans eq.symm
  have pre : p.origin∈closedPart (UpperChain V) p.origin.1 e.point.1 :=
    List.mem_filter.mpr ⟨mem_upperChain.mpr p.rays.vertex,decide_eq_true ⟨le_rfl,pe.le⟩⟩
  have post : q.origin∈closedPart (UpperChain V) f.point.1 q.origin.1 :=
    List.mem_filter.mpr ⟨mem_upperChain.mpr q.rays.vertex,decide_eq_true ⟨fq.le,le_rfl⟩⟩
  have pv := mem_upperChain.mp (List.mem_filter.mp (parts ▸ List.mem_append_left _ (List.mem_append_left _ pre))).1
  have qv := mem_upperChain.mp (List.mem_filter.mp (parts ▸ List.mem_append_right _ post)).1
  obtain ⟨a,ap⟩ := PointCertificate.exists_at pv p.inside
  obtain ⟨b,bq⟩ := PointCertificate.exists_at qv q.inside
  let d : SiteInput T := ⟨a.origin,a.rays⟩
  have rows : SiteRows (chainRecord T d) a.origin b.origin xs := by rw [keys,ap,bq]; exact siteKeys_rows d _ _
  have oldLeft (x : ℝ) (m : x∈lo.block.items) : (chainRecord T d x).p∈upperVertices V ∧ (chainRecord T d x).p.1<e.point.1 := by
    obtain ⟨z,hz,key⟩ := List.mem_map.mp (List.mem_filter.mp (lo.keys ▸ m)).1
    have range : x∈Icc p.origin.1 e.point.1 := ((siteKeys_rows (⟨p.origin,p.rays⟩ : SiteInput V) p.origin e.point).extent x (lo.keys ▸ m))
    have h : z∈closedPart (UpperChain V) p.origin.1 e.point.1 := List.mem_filter.mpr ⟨hz,decide_eq_true (key ▸ range)⟩
    have next := mem_upperChain.mp (List.mem_filter.mp (parts ▸ List.mem_append_left _ (List.mem_append_left _ h))).1
    have where_ : z.1∈Icc a.origin.1 b.origin.1 := ⟨ap ▸ key ▸ range.1,bq ▸ key ▸ (range.2.trans (gap.trans fq).le)⟩
    rw [←key,rows.lookup next where_]
    exact ⟨mem_upperChain.mp hz,lt_of_le_of_ne (key ▸ range.2) (e.no_vertex (mem_upperChain.mp hz))⟩
  have oldRight (x : ℝ) (m : x∈hi.block.items) : (chainRecord T d x).p∈upperVertices V ∧ f.point.1<(chainRecord T d x).p.1 := by
    obtain ⟨z,hz,key⟩ := List.mem_map.mp (List.mem_filter.mp (hi.keys ▸ m)).1
    have range : x∈Icc f.point.1 q.origin.1 := ((siteKeys_rows (⟨p.origin,p.rays⟩ : SiteInput V) f.point q.origin).extent x (hi.keys ▸ m))
    have h : z∈closedPart (UpperChain V) f.point.1 q.origin.1 := List.mem_filter.mpr ⟨hz,decide_eq_true (key ▸ range)⟩
    have next := mem_upperChain.mp (List.mem_filter.mp (parts ▸ List.mem_append_right _ h)).1
    have where_ : z.1∈Icc a.origin.1 b.origin.1 := ⟨ap ▸ key ▸ ((pe.trans gap).le.trans range.1),bq ▸ key ▸ range.2⟩
    rw [←key,rows.lookup next where_]
    exact ⟨mem_upperChain.mp hz,lt_of_le_of_ne (key ▸ range.1) (f.no_vertex (mem_upperChain.mp hz)).symm⟩
  have inside := joined_inside p q e f L R gap former reverse forward localCuts revCuts shrunk frag
  obtain ⟨added,calls,proof_,num,cover⟩ := join_streak p q a b ap.symm bq.symm e f pe gap fq lo.block hi.block M rows oldLeft oldRight shrunk
    (fun x m => inside _ (chainRecord T d x).ray.vertex (by simpa only [ap,bq,rows.key x m] using rows.extent x m))
  exact ⟨a,b,d,added,calls,ap,bq,by simpa only [ap,bq] using keys,proof_,num,cover⟩

end DCH.Merger
