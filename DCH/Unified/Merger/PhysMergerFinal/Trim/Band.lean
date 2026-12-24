module
public import DCH.Unified.Merger.PhysMergerFinal.Trim.Contact
import Mathlib.Tactic

/-! The directed cut retains exactly the new closed part in the original
order. Each strictly intervening stationary vertex pays for one step of
the search, including when the contact lies on the first edge. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Start.Trim
open PointerMachine HeapFrame DCH.Merger
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open TieBookWrapper (Heap)
open ColumnRay PerturbCmp Overlay TwoPhaseEngine TwoPhaseEngine.Contact
open scoped Classical

variable {S T V U : Finset Point} {H G : Finset Shortcut} {τ : Params}
  {x y c : ℝ} {east : Bool} {z : SiteData} {b : BoundRec} {v a r : Loc}
  {vs xs ys pre post : List Loc} {s : State} {f : Heap} {q : Exact.Query}
  {i : SiteEnd S V G} {e : EdgeEquality S T H}

theorem band_count (old : xs.map (Loc.eval τ) = band east S x y)
    (new : vs.map (Loc.eval τ) = band east S c y)
    (lt : axis east x < axis east c) (le : axis east c ≤ axis east y) :
    (between east S x c).card ≤ xs.length - vs.length := by
  have nd (v : ℝ) : (band east S v y).Nodup :=
    ordered_band.imp fun lt eq => lt.ne (congrArg Prod.fst eq)
  have sub : (band east S c y).toFinset ⊆ (band east S x y).toFinset := by
    intro p m
    obtain ⟨mp,h,w⟩ := mem_band.mp (List.mem_toFinset.mp m)
    exact List.mem_toFinset.mpr (mem_band.mpr ⟨mp,lt.le.trans h,w⟩)
  have remaining : between east S x c ⊆
      (band east S x y).toFinset \ (band east S c y).toFinset := by
    intro p m
    obtain ⟨mp,h,w⟩ := Finset.mem_filter.mp m
    exact Finset.mem_sdiff.mpr ⟨List.mem_toFinset.mpr (mem_band.mpr
      ⟨mem_vertexFinset.mp mp,h.le,w.le.trans le⟩),
      fun bad => w.not_ge (mem_band.mp (List.mem_toFinset.mp bad)).2.1⟩
  have h := Finset.card_le_card remaining
  rwa [Finset.card_sdiff_of_subset sub,List.toFinset_card_of_nodup (nd x),
    List.toFinset_card_of_nodup (nd c),←old,←new,List.length_map,List.length_map] at h

theorem retained {p r : Point} (old : xs.map (Loc.eval τ) = band east S x y)
    (lt : axis east x < axis east c) (edge : Through east S c p r)
    (sub : vs.Sublist xs)
    (keep : ∀ v, v ∈ vs ↔ v ∈ xs ∧ axis east p.1 < col east τ v) :
    vs.map (Loc.eval τ) = band east S c y := by
  have ord : (xs.map (Loc.eval τ)).Pairwise (fun p q => p.1 < q.1) := old.symm ▸ ordered_band
  have l := ord.sublist (sub.map _)
  have r := ordered_band (east:=east) (S:=S) (x:=c) (y:=y)
  have nd {ps : List Point} (sorted : ps.Pairwise (fun p q => p.1 < q.1)) : ps.Nodup :=
    sorted.imp fun lt eq => lt.ne (congrArg Prod.fst eq)
  apply List.Perm.eq_of_pairwise (fun _ _ _ _ a b => (a.asymm b).elim) l r
  apply (List.perm_ext_iff_of_nodup (nd l) (nd r)).mpr
  intro w
  constructor
  · intro m
    obtain ⟨v,mv,rfl⟩ := List.mem_map.mp m
    obtain ⟨mx,after_⟩ := (keep v).mp mv
    have point : v.eval τ ∈ band east S x y := old ▸ List.mem_map_of_mem mx
    obtain ⟨mem,_,h⟩ := mem_band.mp point
    exact mem_band.mpr ⟨mem,edge.2.2.le.trans (no_gap edge.1 mem after_),h⟩
  intro m
  obtain ⟨mem,h,w⟩ := mem_band.mp m
  have prev := mem_band.mpr ⟨mem,lt.le.trans h,w⟩
  rw [←old] at prev
  obtain ⟨v,mv,rfl⟩ := List.mem_map.mp prev
  exact List.mem_map_of_mem ((keep v).mpr ⟨mv,edge.2.1.trans_le h⟩)

theorem remaining (old : xs.map (Loc.eval τ) = band east S x y)
    (lt : axis east x < axis east c) (edge : Through east S c (a.eval τ) (r.eval τ))
    (cut : xs = pre ++ a :: post) :
    (kept (!east) pre post).map (Loc.eval τ) = band east S c y := by
  have ord : (xs.map (Loc.eval τ)).Pairwise (fun p q => p.1 < q.1) := old.symm ▸ ordered_band
  rw [List.pairwise_map,cut,List.pairwise_append] at ord
  apply retained old lt edge
  · rw [cut]
    cases east
    · exact List.sublist_append_left ..
    exact (List.Sublist.cons _ (List.Sublist.refl _)).trans (List.sublist_append_right ..)
  intro v
  have low (m : v ∈ pre) : (v.eval τ).1 < (a.eval τ).1 :=
    ord.2.2 _ m _ List.mem_cons_self
  have high (m : v ∈ post) : (a.eval τ).1 < (v.eval τ).1 :=
    (List.pairwise_cons.mp ord.2.1).1 _ m
  cases east <;> simp [kept,cut,col,axis]
  · refine ⟨fun m => ⟨.inl m,low m⟩,?_⟩
    rintro ⟨m,h⟩
    rcases m with m|rfl|m
    · exact m
    · exact (lt_irrefl _ h).elim
    exact ((high m).asymm h).elim
  refine ⟨fun m => ⟨.inr (.inr m),high m⟩,?_⟩
  rintro ⟨m,h⟩
  rcases m with m|rfl|m
  · exact ((low m).asymm h).elim
  · exact (lt_irrefl _ h).elim
  exact m

theorem outside (old : xs.map (Loc.eval τ) = band east S x y)
    (lt : axis east x < axis east c) (edge : Through east S c (a.eval τ) (r.eval τ))
    (miss : col east τ a < axis east x) :
    xs.map (Loc.eval τ) = band east S c y := by
  apply retained old lt edge (List.Sublist.refl _)
  intro v
  refine ⟨fun m => ⟨m,?_⟩,And.left⟩
  have point : v.eval τ ∈ band east S x y := old ▸ List.mem_map_of_mem m
  exact miss.trans_le (mem_band.mp point).2.1

end DCH.Unified.Merger.PhysMergerFinal.Start.Trim
