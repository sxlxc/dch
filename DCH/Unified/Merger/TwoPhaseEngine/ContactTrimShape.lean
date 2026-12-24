module
public import DCH.Unified.Merger.TwoPhaseEngine.ContactTrimCut
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.TwoPhaseEngine.Contact
open PointerMachine HeapFrame DCH.Merger DisjointCore DisjointCoreFront DisjointCoreTwoPhase
open ColumnRay SymbolicApply FingerTree24Mut PerturbCmp Overlay DCH.Unified.JoinDelete
open TieBookWrapper (Heap)
open scoped Classical

variable {s t u : State} {f : Heap} {q : Exact.Query} {east pick : Bool} {τ : Params}

open OracleArray CertRefine Set
open SplitterFast (fastSplitter)
variable {z : SiteData} {v : Loc} {pre post : List Loc} {back : Bool}

variable {S T : Finset Point} {H : Finset Shortcut} {e : EdgeEquality S T H}
  {p r : Point} {sl : Slice (SiteInput S)} {a : Loc}

def Cached (f : Heap) (a : Loc) := TaggedPointRow f a.cache a.point

theorem Cached.same (l : Cached f a) (d : Cached f v) (eq : a.cache = v.cache) :
    a.eval τ = v.eval τ := by
  unfold Cached at l d
  rw [←eq] at d
  exact congrArg (TaggedPoint.eval τ) (Scan.cache_eq l d)

theorem locate (rows : SliceRows p r sl)
    (pts : z.inner.map (Loc.eval τ) = sl.items.map SiteInput.p)
    (mem : a.eval τ ∈ upperVertices S) (range : (a.eval τ).1 ∈ Icc p.1 r.1)
    {lane : List Loc} (sub : z.inner ⊆ lane) (nd : (lane.map (Loc.eval τ)).Nodup)
    (ma : a ∈ lane) :
    ∃ pre v post, z.inner = pre ++ v::post ∧ v.eval τ = a.eval τ ∧ a.cache = v.cache ∧
      (∀ u ∈ pre, (u.eval τ).1 < (v.eval τ).1) ∧
      (∀ u ∈ post, (v.eval τ).1 < (u.eval τ).1) := by
  have m := List.mem_map.mpr (rows.complete _ mem range)
  rw [←pts] at m
  obtain ⟨v,mv,eq⟩ := List.mem_map.mp m
  obtain ⟨pre,post,shape⟩ := List.append_of_mem mv
  have ord : (z.inner.map (Loc.eval τ)).Pairwise (fun p q => p.1 < q.1) := by
    rw [pts];exact List.pairwise_map.mpr rows.ordered
  rw [List.pairwise_map,shape,List.pairwise_append] at ord
  refine ⟨pre,v,post,shape,eq,?_,fun _ m => ord.2.2 _ m _ List.mem_cons_self,
    (List.pairwise_cons.mp ord.2.1).1⟩
  exact congrArg Loc.cache (List.inj_on_of_nodup_map nd ma (sub mv) eq.symm)

theorem clipped (rows : SliceRows p r sl)
    (pts : z.inner.map (Loc.eval τ) = sl.items.map SiteInput.p)
    {vs : List Loc} (sub : vs.Sublist z.inner) {side : TrimSide} {y : ℝ}
    (mem : ∀ v, v ∈ vs ↔ v ∈ z.inner ∧ side.ok y (v.eval τ).1) :
    vs.map (Loc.eval τ) = (trimSlice side y sl).1.items.map SiteInput.p := by
  obtain ⟨_,small,keep⟩ := trimSlice_spec side y sl rows.ordered
  have ord : (sl.items.map SiteInput.p).Pairwise (fun p q => p.1 < q.1) :=
    List.pairwise_map.mpr rows.ordered
  have nd {l : List Point} (h : l.Pairwise (fun p q => p.1 < q.1)) : l.Nodup :=
    h.imp fun lt eq => lt.ne (congrArg Prod.fst eq)
  have l := (pts.symm ▸ ord : (z.inner.map (Loc.eval τ)).Pairwise
    (fun p q => p.1 < q.1)).sublist (sub.map _)
  have r := ord.sublist (small.map _)
  apply List.Perm.eq_of_pairwise (fun _ _ _ _ a b => (a.asymm b).elim) l r
  apply (List.perm_ext_iff_of_nodup (nd l) (nd r)).mpr
  intro q
  have all := List.mem_map (f:=Loc.eval τ) (l:=z.inner) (b:=q)
  rw [pts] at all
  simp only [List.mem_map,mem,keep]
  grind

end DCH.Unified.Merger.TwoPhaseEngine.Contact
