module

public import DCH.Merger.MovingCutSamples
import Mathlib.Tactic

/-! Materialize the strict clipped chain after moving cutting points,
including surviving original vertices, edge crossings and clipped end
columns. A linear upper-hull stack scan suppresses redundant samples. -/

@[expose] public section
noncomputable section
namespace DCH.Merger.Overlay
open Set
open scoped Classical
variable {T : Finset Point} {H : Finset Shortcut}
local notation "B" => clippedRegion (upperClosure T) H

theorem samples_in_clip {V : List MarkedVertex} (chain : V.map MarkedVertex.p=UpperChain T)
    (owners : ∀ v ∈ V, v.Valid H) (sep : (H : Set Shortcut).PairwiseDisjoint (fun h => h.extent (upperClosure T))) :
    ∀ p ∈ allCutSamples V, p ∈ B := by
  intro p hp
  obtain ⟨z,hz,inZ⟩ := List.mem_flatMap.mp hp
  obtain ⟨la,rb⟩ := markedEdges_ends hz
  have edge : markedEdge z ∈ edges (UpperChain T) := by rw [←chain,←markedEdges_original]; exact List.mem_map_of_mem hz
  rcases (mem_cutSamples _ _).mp inZ with rfl|⟨k,side,hit⟩
  · exact MarkedVertex.project_mem (owners _ la) (mem_upperChain.mp (chain ▸ List.mem_map_of_mem la)) sep
  · apply Edge.cross_mem edge _ sep hit
    rcases side with a|b
    · exact ((owners _ la k).mp a).1
    · exact ((owners _ rb k).mp b).1

theorem samples_cover_vertices {V : List MarkedVertex} (chain : V.map MarkedVertex.p=UpperChain T)
    (owners : ∀ v ∈ V, v.Valid H) (sep : (H : Set Shortcut).PairwiseDisjoint (fun h => h.extent (upperClosure T))) :
    ∀ p ∈ ClippedChain T H, p ∈ allCutSamples V := by
  intro p vert
  have atColumn (a : MarkedVertex) (ha : a ∈ V) (col : p.1=a.p.1) : p ∈ allCutSamples V := by
    have hv : a.p ∈ upperVertices T := mem_upperChain.mp (chain ▸ List.mem_map_of_mem ha)
    have higher := a.projection_top (owners _ ha) hv vert.1 col
    have opposite : a.project.2 ≤ p.2 := by
      have orig := a.project_mem (owners _ ha) hv sep
      have same : (p.1,a.project.2)=a.project := Prod.ext (col.trans a.project_x.symm) rfl
      have cp : p ∈ upperVertices (discretize T H) := by change p ∈ (upperClosure (discretize T H)).extremePoints ℝ; rwa [discretize_exact]
      apply upperVertex_top cp
      rw [same,discretize_exact]
      exact orig
    have eq : p=a.project := Prod.ext (col.trans a.project_x.symm) (higher.antisymm opposite)
    have first : a ∈ (markedEdges V).map Prod.fst := by simpa using ha
    obtain ⟨z,hz,zv⟩ := List.mem_map.mp first
    exact List.mem_flatMap.mpr ⟨z,hz,(mem_cutSamples z p).mpr (.inl (zv ▸ eq))⟩
  by_cases source : ∃ a ∈ V, p.1=a.p.1
  · obtain ⟨a,ha,eq⟩ := source; exact atColumn a ha eq
  have no {v : Point} (h : v ∈ UpperChain T) : p.1≠v.1 := by
    rw [←chain] at h
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp h
    exact fun eq => source ⟨a,ha,eq⟩
  have act : ∃ k ∈ H, p.2=k.height p.1 := by
    by_contra! none
    have old := extreme_of_strict_cuts (convex_upperClosure T) vert (fun k hk =>
      lt_of_le_of_ne ((mem_clippedRegion.mp vert.1).2 k hk) (none k hk))
    exact no (mem_upperChain.mpr old) rfl
  obtain ⟨k,hk,eq⟩ := act
  have front := on_outer_of_active vert k hk eq sep
  rcases (upperHull_iff_graph_or_ray p).mp front with ⟨e,he,on⟩|ray
  · have origin := edge_shape (upperChain_increasing T) he
    have rightV : e.r ∈ UpperChain T := by
      rcases origin.2 with same|adj
      · exact same ▸ origin.1
      · exact List.mem_toFinset.mp adj.2.1
    obtain ⟨hit,owned⟩ := Edge.cutting_owner vert he (lt_of_le_of_ne on.1.1 (no origin.1).symm)
      (lt_of_le_of_ne on.1.2 (no rightV)) on.2 hk eq sep
    rw [←chain,←markedEdges_original] at he
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp he
    obtain ⟨vA,vB⟩ := markedEdges_ends hz
    refine List.mem_flatMap.mpr ⟨z,hz,(mem_cutSamples z p).mpr (.inr ⟨k,?_,hit⟩)⟩
    exact owned.imp (fun h => (owners _ vA k).mpr ⟨hk,h⟩) (fun h => (owners _ vB k).mpr ⟨hk,h⟩)
  · obtain ⟨⟨a,ha,l⟩,⟨b,hb,r⟩⟩ := ray.1
    exact (ray.2.1 ⟨⟨a,ha,lt_of_le_of_ne l (no ha).symm⟩,b,hb,lt_of_le_of_ne r (no hb)⟩).elim

theorem materialized_chain {V : List MarkedVertex} (chain : V.map MarkedVertex.p=UpperChain T)
    (owners : ∀ v ∈ V, v.Valid H) (sep : (H : Set Shortcut).PairwiseDisjoint (fun h => h.extent (upperClosure T))) :
    (Scan.build (allCutSamples V)).1 = UpperChain (discretize T H) := by
  have pointOrder : (V.map MarkedVertex.p).Pairwise (fun a b => a.1 < b.1) := by rw [chain]; exact upperChain_increasing T
  have ordered : V.Pairwise (fun a b => a.p.1 < b.p.1) := (List.pairwise_map (f:=MarkedVertex.p) (R:=fun a b : Point => a.1<b.1)).mp pointOrder
  have inClip := samples_in_clip chain owners sep
  have cover := samples_cover_vertices chain owners sep
  let X := (allCutSamples V).toFinset
  have exactRegion : upperClosure X = upperClosure (discretize T H) := by
    apply Set.Subset.antisymm
    · apply upperClosure_min
      intro z hz
      rw [discretize_exact]
      exact inClip z (List.mem_toFinset.mp hz)
    · rw [←upperClosure_upperVertices (discretize T H)]
      apply upperClosure_mono
      intro z hz
      change z∈(upperClosure (discretize T H)).extremePoints ℝ at hz
      rw [discretize_exact] at hz
      exact List.mem_toFinset.mpr (cover _ hz)
  rw [Scan.build_correct (samples_order V ordered)]
  have mem p : p ∈ UpperChain X ↔ p ∈ UpperChain (discretize T H) := by simp only [mem_upperChain,upperVertices,exactRegion]
  have a := upperChain_increasing X
  have b := upperChain_increasing (discretize T H)
  have nd {L : List Point} (h : L.Pairwise (fun a b => a.1 < b.1)) : L.Nodup := h.imp (fun lt eq => lt.ne (congrArg Prod.fst eq))
  exact (List.perm_ext_iff_of_nodup (nd a) (nd b) |>.mpr mem).eq_of_pairwise
    (fun _ _ _ _ u v => (u.asymm v).elim) a b

/-- Guard matching, numerical intersections of both possible lines per
original edge, and canonical strict-hull construction. -/
def materializeCuts (G : List CutGuard) (L : List Point) : List Point × ℕ :=
  let input := cutOwners G L
  let samples := allCutSamples input.1
  let out := Scan.build samples
  (out.1,input.2 + 5*input.1.length + out.2)

theorem materializeCuts_correct (G : List CutGuard) {H : Finset Shortcut} (guard : Guarded G H (UpperChain T))
    (ord : G.Pairwise fun a b => a.hi < b.lo) (sep : (H : Set Shortcut).PairwiseDisjoint (fun h => h.extent (upperClosure T))) :
    (materializeCuts G (UpperChain T)).1=UpperChain (discretize T H) ∧
      (materializeCuts G (UpperChain T)).2 ≤ 14*(UpperChain T).length+2*G.length := by
  obtain ⟨chain,valid⟩ := cutOwners_correct G (UpperChain T) H guard (upperChain_increasing T) ord
  let V := (cutOwners G (UpperChain T)).1
  have length : V.length=(UpperChain T).length := by simpa [V] using congrArg List.length chain
  have linear := cutOwners_cost G (UpperChain T)
  have stack := Scan.visits_le (allCutSamples V)
  have samples := samples_length V
  refine ⟨materialized_chain chain valid sep,?_⟩
  change (cutOwners G (UpperChain T)).2+5*V.length+(Scan.build (allCutSamples V)).2 ≤ _
  omega

end DCH.Merger.Overlay
