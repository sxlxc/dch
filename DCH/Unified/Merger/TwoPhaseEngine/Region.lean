module
public import DCH.Unified.Merger.TwoPhaseEngine.FrontEntry
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.TwoPhaseEngine
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront DisjointCoreTwoPhase CertRefine
open TieBookWrapper (Heap Split)
open scoped Classical

/-- A list of distinct live addresses outside an unchanged frame. -/
structure Region (h f : Heap) (xs : List ℕ) : Prop where
  unique : xs.Nodup
  free : ∀ i ∈ xs, i ∉ f
  domain : ∀ i, i ∈ h ↔ i ∈ xs ∨ i ∈ f
  keep : Seed.Contains f h

namespace Region
variable {h g f d : Heap} {xs ys : List ℕ}

theorem of_split (sp : Split h g f) (keys : g.keys = xs.toFinset) (nd : xs.Nodup) :
    Region h f xs := by
  have mem (i) : i ∈ g ↔ i ∈ xs := by rw [←Finmap.mem_keys,keys,List.mem_toFinset]
  exact ⟨nd,fun i m => sp.sep i ((mem i).mpr m),fun i => by rw [sp.eq,Finmap.mem_union,mem],
    fun _ _ lk => (swapSplit sp).read lk⟩

theorem split (a : Region h f xs) : ∃ o, Split h o f ∧ o.keys = xs.toFinset := by
  obtain ⟨o,part,_⟩ := DisjointCoreFront.separate a.keep
  refine ⟨o,swapSplit part,?_⟩
  ext i
  rw [Finmap.mem_keys,List.mem_toFinset]
  have dom := a.domain i
  rw [part.eq,Finmap.mem_union] at dom
  have := a.free i
  have := part.sep i
  tauto

theorem perm (a : Region h f xs) (eq : xs.Perm ys) : Region h f ys :=
  ⟨eq.nodup_iff.mp a.unique,fun i m => a.free i (eq.mem_iff.mpr m),
    fun i => by rw [a.domain,eq.mem_iff],a.keep⟩

theorem push (a : Region g f xs) (sp : Split h d g) :
    Region h f (d.keys.toList ++ xs) := by
  have off (i) (m : i ∈ d) : i ∉ xs ∧ i ∉ f :=
    not_or.mp (mt (a.domain i).mpr (sp.sep i m))
  refine ⟨List.nodup_append.mpr ⟨Finset.nodup_toList _,a.unique,?_⟩,?_,?_,
    fun _ _ lk => (swapSplit sp).read (a.keep _ _ lk)⟩
  · intro i hi j hj eq
    subst j
    exact (off i (Finmap.mem_keys.mp (Finset.mem_toList.mp hi))).1 hj
  · intro i m
    rw [List.mem_append,Finset.mem_toList,Finmap.mem_keys] at m
    exact m.elim (fun h => (off _ h).2) (a.free i)
  intro i
  rw [sp.eq,Finmap.mem_union,a.domain,List.mem_append,Finset.mem_toList,Finmap.mem_keys,or_assoc]

theorem pop (a : Region h f (d.keys.toList ++ xs)) (sp : Split h d g) : Region g f xs := by
  obtain ⟨_,nd,sep⟩ := List.nodup_append.mp a.unique
  have off (i) (m : i ∈ f) : i ∉ d := fun hd =>
    a.free _ (List.mem_append_left _ (Finset.mem_toList.mpr (Finmap.mem_keys.mpr hd))) m
  refine ⟨nd,fun _ m => a.free _ (List.mem_append_right _ m),?_,?_⟩
  · intro i
    have dom := a.domain i
    rw [sp.eq,Finmap.mem_union,List.mem_append,Finset.mem_toList,Finmap.mem_keys] at dom
    by_cases m : i ∈ d
    · exact iff_of_false (sp.sep _ m) (fun bad => bad.elim
        (fun h => sep _ (Finset.mem_toList.mpr (Finmap.mem_keys.mpr m)) _ h rfl)
        (fun h => off _ h m))
    simpa [m] using dom
  intro i r lk
  have rd := a.keep i r lk
  rwa [sp.eq,Finmap.lookup_union_right (off _ (Finmap.mem_of_lookup_eq_some lk))] at rd

theorem update (a : Region h f xs) (keys : g.keys = h.keys)
    (away : ∀ i, i ∈ f → g.lookup i = h.lookup i) : Region g f xs := by
  refine ⟨a.unique,a.free,fun i => ?_,fun i _ lk =>
    (away i (Finmap.mem_of_lookup_eq_some lk)).trans (a.keep _ _ lk)⟩
  rw [← Finmap.mem_keys,keys,Finmap.mem_keys,a.domain]

end Region
end DCH.Unified.Merger.TwoPhaseEngine
