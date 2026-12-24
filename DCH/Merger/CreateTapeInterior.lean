module

public import Cslib.Algorithms.Lean.TimeM
public import DCH.Merger.CreateTapeSamples
import Mathlib.Tactic

/-! Three eligible vertices in one marker gap force the middle one out of the renewed chain. The proof allows the outer two to be hidden before renewal. -/
@[expose] public section
noncomputable section
namespace DCH.Merger
open Set Overlay CreateShortcuts ShortcutRuns MarkerGap Cslib.Algorithms.Lean
open scoped Classical
variable {S T : Finset Point} {H : Finset Shortcut} {Z : Set ℝ} {a b c : ℝ}
  {E F : Finset Point} {gs hs : List (MarkerGap S T H)}

namespace CreateShortcuts
open ShortcutGuardScan (Ordered Increasing)
variable {l mid r : List CutGuard} {ms : List Point} {blocks : List Block}

variable {K N : Finset Shortcut} {x : ℝ} {old next : List CutGuard} {g : CutGuard}

open ShortcutGuardScan (CutHits)
variable {o : Result × List CutGuard} {p q z : Point} {parts : List (List Point)}

/-- Every point strictly cut by an old line in the write interval belongs
to the orientation where this shortcut schedule runs. -/
def CoversCuts (T : Finset Point) (H : Finset Shortcut) (a b : ℝ) (Z : Set ℝ) :=
  ∀p∈upperVertices T,p.1∈Ioo a b → ∀k∈H,k.height p.1<p.2 → p.1∈Z

theorem Renewed.excludes {m : MarkerGap S T H}
    (result : Renewed Z E gs l mid r o) (mm : m∈gs)
    (left : q∈m.eligible (guarded T H (shield l r E)))
    (center : p∈m.eligible (guarded T H (shield l r E)))
    (right : z∈m.eligible (guarded T H (shield l r E)))
    (qp : q.1<p.1) (pz : p.1<z.1) :
    p∉ClippedChain T (wings l r ∪ o.1.family) := by
  let R := guarded T H (shield l r E)
  have ord : Sorted (m.eligible R) := ((upperChain_increasing T).filter _).filter _
  have props := cutRun_bounds _ ord
  cases eq : cutRun (m.eligible R) with
  | none =>
    rw [eq] at props
    have nd : ({q,p,z} : Finset Point).card=3 := by
      have h₁ : q≠p := fun h => qp.ne (congrArg Prod.fst h)
      have h₂ : q≠z := fun h => (qp.trans pz).ne (congrArg Prod.fst h)
      have h₃ : p≠z := fun h => pz.ne (congrArg Prod.fst h)
      simp [h₁,h₂,h₃]
    have sub : ({q,p,z} : Finset Point)⊆(m.eligible R).toFinset := by
      simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff,List.mem_toFinset]
      exact ⟨left,center,right⟩
    have := (Finset.card_le_card sub).trans (List.toFinset_card_le _)
    change (m.eligible R).length≤2 at props
    omega
  | some k =>
    rw [eq] at props
    have mem : k∈wings l r ∪ o.1.family := by
      rw [result.geometry]
      exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
        ⟨m,List.mem_toFinset.mpr mm,by simpa [guardedCut] using eq⟩)
    have real (v : Point) (hv : v∈m.eligible R) := (mem_vertices.mp (List.mem_filter.mp hv).1).1
    have killed := (k.cut_vertices (real _ props.left) (real _ props.right) (real _ center)).mpr
      ⟨(props.bounds _ left).1.trans_lt qp,pz.trans_le (props.bounds _ right).2⟩
    intro alive
    exact killed (mem_clippedRegion.mpr ⟨(mem_clippedRegion.mp alive.1).1,
      by simpa using (mem_clippedRegion.mp alive.1).2 k mem⟩)

theorem Renewed.omission {m : MarkerGap S T H}
    (result : Renewed Z E gs l mid r o) (plan : MarkerSchedule Z a b E gs)
    (index : Extents T H (l++mid++r))
    (sep : (H : Set Shortcut).PairwiseDisjoint (fun k => k.extent (upperClosure T)))
    (mg : g∈l++mid++r) (gone : g.cut∉wings l r ∪ o.1.family) (mm : m∈gs)
    (center : p.1∈m.slab) (hit : CutHits g p) {y : Point} (hy : CutHits g y)
    (samples : ∀v : Point,v.1∈Ioo a b → (v∈data parts ↔ v∈upperVertices T))
    (mem : y∈data parts) : y∈m.eligible (guarded T H (shield l r E)) := by
  have old := (index.members _).mpr ⟨g,mg,rfl⟩
  have none : g.cut∉guarded T H (shield l r E) := by
    rw [result.geometry] at gone
    exact fun h => gone (Finset.mem_union_left _ h)
  have clear (v) (hv : v∈E) : v.1∉Icc g.lo g.hi := by
    intro bad
    exact none (Finset.mem_filter.mpr ⟨old,v,Finset.mem_union_left _ hv,(index.geometry _ mg).symm ▸ bad⟩)
  obtain ⟨ml,mh⟩ := plan.ends m mm
  have lo := clear _ ml
  have hi := clear _ mh
  have sy : y.1∈m.slab := by
    simp only [slab,CutHits,mem_Ioo,mem_Icc] at center hit hy lo hi ⊢
    grind
  refine List.mem_filter.mpr ⟨mem_vertices.mpr ⟨(samples y (gap_between plan mm sy)).mp mem,sy⟩,decide_eq_true ?_⟩
  intro k mk other
  have ne : g.cut≠k := fun e => none (e.symm ▸ mk)
  exact Set.disjoint_left.mp (sep old (Finset.mem_filter.mp mk).1 ne) (show y.1∈g.cut.extent (upperClosure T) from (index.geometry _ mg).symm ▸ hy) other


/-- The compressed blocks contain every original source vertex which
is still visible on the new clipped chain in the write interval. -/
theorem Renewed.sampled (result : Renewed Z E gs l mid r o) (plan : MarkerSchedule Z a b E gs)
    (index : Extents T H (l++mid++r))
    (sep : (H : Set Shortcut).PairwiseDisjoint (fun k => k.extent (upperClosure T)))
    (cover : CoversCuts T H a b Z) (samples : Samples T a b (l++mid++r) blocks)
    (inside : p.1∈Ioo a b) (real : p∈upperVertices T)
    (alive : p∈ClippedChain T (wings l r ∪ o.1.family)) : p∈columns blocks := by
  obtain ⟨_,fit,order,source⟩ := samples
  have mem := (source _ inside).mpr real
  by_contra miss
  obtain ⟨g,mg,u,mu,v,mv,hu,hv,up,pv⟩ := omitted_guard fit order mem miss
  have old := (index.members _).mpr ⟨g,mg,rfl⟩
  have left : u.1∈g.cut.extent (upperClosure T) := (index.geometry _ mg).symm ▸ hu
  have right : v.1∈g.cut.extent (upperClosure T) := (index.geometry _ mg).symm ▸ hv
  have hit : CutHits g p := ⟨hu.1.trans up.le,pv.le.trans hv.2⟩
  have gone : g.cut∉wings l r ∪ o.1.family :=
    fun kept => g.cut.no_vertex_between kept result.separate alive left right up pv
  have high := SpliceView.above_intermediate g.cut
    (a:=(u.1,g.cut.height u.1)) (b:=(v.1,g.cut.height v.1)) up pv left right real le_rfl le_rfl
  rcases plan.covers p.1 inside (cover _ real inside g.cut old high) with marker|⟨m,mm,slab⟩
  · obtain ⟨c,mc,hc⟩ := marker
    apply gone
    rw [result.geometry]
    refine Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨old,c,Finset.mem_union_left _ mc,?_⟩)
    rw [hc,index.geometry _ mg]
    exact hit
  · have eligible {y} (hy : CutHits g y) := result.omission plan index sep mg gone mm slab hit hy source
    exact result.excludes mm (eligible hu mu) (eligible hit mem) (eligible hv mv) up pv alive

end CreateShortcuts

end DCH.Merger
