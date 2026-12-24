module

public import DCH.Merger.StreakSweep
import Mathlib.Tactic

/-! The numerical scan of ordinary streaks produces conservative,
non-overlapping effective shortcuts. The four-segment spacing bound is
with respect to the actual equality and selected-ray records. -/

@[expose] public section
noncomputable section
namespace DCH.Merger
open Set Overlay MarkerGap
open scoped Classical

def AtEnd (G : List ColumnBand) (x : ℝ) := ∃ g ∈ G, x = g.1 ∨ x = g.2

theorem gapColumns_ends (lo hi : ℝ) (V : List Selected) (x : ℝ) :
    AtEnd (gapColumns lo hi V) x ↔ x = lo ∨ x = hi ∨ ∃ v ∈ V, x = v.left.1 ∨ x = v.right.1 := by
  induction V generalizing lo with
  | nil => simp [AtEnd,gapColumns]
  | cons v vs ih =>
    have split (p : ColumnBand) (L : List ColumnBand) : AtEnd (p::L) x ↔ (x = p.1 ∨ x = p.2) ∨ AtEnd L x := by
      simp [AtEnd]
    simp only [gapColumns,split,ih,List.mem_cons]
    grind

theorem ordered_alternatives {α : Type*} {R : α → α → Prop} {xs : List α} (ord : xs.Pairwise R)
    {a b : α} (ha : a ∈ xs) (hb : b ∈ xs) : a = b ∨ R a b ∨ R b a := by
  induction xs with
  | nil => contradiction
  | cons y ys ih =>
    obtain ⟨first,tail⟩ := List.pairwise_cons.mp ord
    rcases List.mem_cons.mp ha with h | ays
    · rcases List.mem_cons.mp hb with h' | bys
      · exact .inl (h.trans h'.symm)
      · exact .inr (.inl (h ▸ first _ bys))
    · rcases List.mem_cons.mp hb with h' | bys
      · exact .inr (.inr (h' ▸ first _ ays))
      · exact ih tail ays bys

theorem outside_gap {G : List ColumnBand} (ord : G.Pairwise (fun p q => p.2 ≤ q.1))
    (wd : ∀ g ∈ G, g.1 ≤ g.2) {z : ℝ} (endpoint : AtEnd G z) {g : ColumnBand} (hg : g ∈ G) :
    z ∉ Ioo g.1 g.2 := by
  obtain ⟨j,hj,hz⟩ := endpoint
  have ord' := ordered_alternatives ord hj hg
  have := wd j hj
  rcases hz with rfl | rfl <;> rcases ord' with rfl | a | a <;> simp_all <;> grind

variable {S T : Finset Point} {H : Finset Shortcut}
local notation "G" => MarkerGap S T H
local notation "C" => PointCertificate S T H

theorem disjoint_of_ordered {gs : List G} (ord : gs.Pairwise (fun a b => a.hi.1 ≤ b.lo.1)) :
    (gs.toFinset : Set G).PairwiseDisjoint slab := by
  intro a ha b hb ne
  obtain h | h := (ordered_alternatives ord (List.mem_toFinset.mp ha) (List.mem_toFinset.mp hb)).resolve_left ne
  all_goals exact Set.disjoint_left.mpr fun x hx hy => by unfold slab at hx hy; simp only [mem_Ioo] at hx hy; grind

/-- Actual finite markers for one ordinary streak. -/
def streakMarkers (a b : Point) (V : List Selected) : Finset Point :=
  {a,b} ∪ (V.map Selected.left).toFinset ∪ (V.map Selected.right).toFinset

theorem streakMarkers_ends (a b : Point) (V : List Selected) (x : ℝ) :
    (∃ p ∈ streakMarkers a b V, p.1 = x) ↔ AtEnd (gapColumns a.1 b.1 V) x := by
  rw [gapColumns_ends]
  simp [streakMarkers]
  grind

theorem ColumnTiling.covers {gs : List G} {lo hi : ℝ} {cols : List ColumnBand}
    (tile : ColumnTiling lo hi cols) (E : Finset Point)
    (ends : ∀ x, (∃ p ∈ E, p.1 = x) ↔ AtEnd cols x)
    (sub : ∀ g ∈ cols, g ∈ gs.map (fun m => (m.lo.1,m.hi.1))) : Covers gs.toFinset E := by
  intro a ha b hb ab adj
  have ea := (ends a.1).mp ⟨a,ha,rfl⟩
  have eb := (ends b.1).mp ⟨b,hb,rfl⟩
  have inRange (p : Point) (ep : AtEnd cols p.1) : lo ≤ p.1 ∧ p.1 ≤ hi := by
    obtain ⟨j,hj,eq⟩ := ep
    obtain ⟨l,w,r⟩ := tile.member hj
    rcases eq with eq | eq <;> rw [eq] <;> grind
  obtain ⟨g,hg,al,ar⟩ := tile.locate (inRange a ea).1 (ab.trans_le (inRange b eb).2)
  have wd (j : ColumnBand) (hj : j ∈ cols) := (tile.member hj).2.1
  have ag := outside_gap tile.ordered wd ea hg
  have bg := outside_gap tile.ordered wd eb hg
  have left : g.1 = a.1 := al.antisymm (le_of_not_gt (fun lt => ag ⟨lt,ar⟩))
  have endG : AtEnd cols g.2 := ⟨g,hg,.inr rfl⟩
  obtain ⟨p,hp,eq⟩ := (ends g.2).mpr endG
  have right : g.2 = b.1 := by
    apply le_antisymm
    · exact le_of_not_gt (fun lt => bg ⟨left ▸ ab,lt⟩)
    · exact le_of_not_gt (fun lt => adj p hp (eq ▸ ⟨ar,lt⟩))
  obtain ⟨m,hm,me⟩ := List.mem_map.mp (sub _ hg)
  exact ⟨m,List.mem_toFinset.mpr hm,(congrArg Prod.fst me).trans left,(congrArg Prod.snd me).trans right⟩

/-- All four-segment tests refer to the same globally shortened outer chain.
Each streak's marker set consists of its two real equalities and the exits
of the selected origins strictly between them. -/
theorem sweep_spacing {S T : Finset Point} (B : List ColumnBand) (Q : List (PointCertificate S T ∅))
    (maximal : PointCertificate.Maximal Q.toFinset) (sorted : Q.Pairwise (fun p q => p.origin.1 < q.origin.1))
    (ordered : B.Pairwise (fun p q => p.2 ≤ q.1)) (bands : ∀ b ∈ B, Ordinary (S:=S) (T:=T) (H:=∅) b)
    (a z : EdgeEquality S T ∅) (one : (a.point.1,z.point.1) ∈ B) (lt : a.point.1 < z.point.1)
    (inside : (SiteEnd.equality a).Inside (.equality z)) :
    let V := Q.map Selected.ofCertificate
    let E := streakMarkers a.point z.point (V.filter (inBand (a.point.1,z.point.1)))
    let K := (sweepShortcuts B V (UpperChain T)).1.toFinset
    (∀ k ∈ K, k.effective T ∧ k.Local (upperClosure S) (upperClosure T)) ∧
    (K : Set Shortcut).PairwiseDisjoint (fun h => h.extent (upperClosure T)) ∧
    ∀ (ab bc cd de : SupportedEdge (clippedRegion (upperClosure T) K)), ab.b = bc.a → bc.b = cd.a → cd.b = de.a →
      bc.a ∈ ClippedChain T K → bc.b ∈ ClippedChain T K → cd.b ∈ ClippedChain T K →
      a.point.1 ≤ bc.a.1 → cd.b.1 ≤ z.point.1 →
      ∃ q ∈ E, q ∈ segment ℝ bc.a bc.b ∨ q ∈ segment ℝ cd.a cd.b := by
  let V := Q.map Selected.ofCertificate
  let span := (a.point.1,z.point.1)
  let records := V.filter (inBand span)
  let E := streakMarkers a.point z.point records
  let f := fun b : ColumnBand => gapColumns b.1 b.2 (V.filter (inBand b))
  obtain ⟨gs,cut,map,ord,_⟩ := sweepShortcuts_correct B Q maximal sorted ordered bands
  have wd (b : ColumnBand) (hb : b ∈ B) : b.1 ≤ b.2 := by
    obtain ⟨p,q,rfl,h,_⟩ := bands b hb
    exact h.le
  have eq := selectBands_eq B V ordered wd (List.pairwise_map.mpr sorted)
  change (selectBands B V).1 = B.flatMap f at eq
  have allCols := map.trans eq
  have tile : ColumnTiling a.point.1 z.point.1 (f span) := (scan_streak maximal sorted a z lt inside).1
  have sub (g : ColumnBand) (hg : g ∈ f span) : g ∈ gs.map (fun m => (m.lo.1,m.hi.1)) :=
    allCols ▸ List.mem_flatMap.mpr ⟨span,one,hg⟩
  have ends := streakMarkers_ends a.point z.point records
  have cover := tile.covers E ends sub
  have sep := disjoint_of_ordered ord
  have widths (p : ColumnBand) (hp : p ∈ gs.map (fun m => (m.lo.1,m.hi.1))) : p.1 ≤ p.2 := by
    obtain ⟨b,hb,hp⟩ := List.mem_flatMap.mp (allCols ▸ hp)
    obtain ⟨x,y,rfl,lt',inside'⟩ := bands _ hb
    exact ((scan_streak maximal sorted x y lt' inside').1.member hp).2.1
  have marker (q : Point) (hq : q ∈ E) : q ∈ frontier (clippedRegion (upperClosure T) (family gs.toFinset)) := by
    have ie := (ends q.1).mp ⟨q,hq,rfl⟩
    obtain ⟨g,hg,eqg⟩ := ie
    have out : AtEnd (gs.map (fun m => (m.lo.1,m.hi.1))) q.1 := ⟨g,sub _ hg,eqg⟩
    have orig : q ∈ frontier (clippedRegion (upperClosure T) ∅) := by
      simp only [E,streakMarkers,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton,
        List.mem_toFinset,List.mem_map,records,List.mem_filter,V] at hq
      rcases hq with ((rfl | rfl) | ⟨_,⟨⟨c,_,rfl⟩,_⟩,rfl⟩) | ⟨_,⟨⟨c,_,rfl⟩,_⟩,rfl⟩
      exacts [a.facing,z.facing,c.leftExit,c.rightExit]
    have h := frontier_at_marker (M:=gs.toFinset) orig (by
      intro m hm
      exact outside_gap (List.pairwise_map.mpr ord) widths out (List.mem_map_of_mem (List.mem_toFinset.mp hm)))
    simpa using h
  dsimp only
  rw [cut]
  refine ⟨?_,family_disjoint sep,?_⟩
  · intro k hk
    exact family_local hk
  · intro ab bc cd de h1 h2 h3 vb vc vd left right
    exact four_segments cover sep marker ab bc cd de h1 h2 h3 vb vc vd
      ⟨a.point,by simp [E,streakMarkers],left⟩ ⟨z.point,by simp [E,streakMarkers],right⟩

end DCH.Merger
