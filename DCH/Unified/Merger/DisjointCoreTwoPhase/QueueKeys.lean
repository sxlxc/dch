module
public import DCH.Unified.Merger.DisjointCoreTwoPhase.Engine
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreTwoPhase
open PointerMachine HeapFrame DCH.Merger DisjointCore DisjointCoreFront CertRefine
open TieBookWrapper (Heap Row Split)
open SplitterFast (fastSplitter)
open scoped Classical

open GuardWindowBridge Schedule PerturbCmp Filter DisjointCoreBack
namespace Emit

variable {xs : List Event} {h phy : Heap} {pool : Finset Point} {es : Entries}

theorem stream_keys (src : LocalSearch.Stream h phy pool es xs) :
    ∀ e ∈ xs, key e = .ptr e.query.sep ∧ e.query.sep ∈ phy ∧ e.slot ∉ phy := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    obtain ⟨_,_,⟨_,val⟩,⟨clip⟩,off,tail⟩ := src
    intro e m
    rcases List.mem_cons.mp m with rfl|m
    · refine ⟨val.divider,?_,off⟩
      have lk := clip.chains.divider
      rw [← Finmap.mem_keys,← clip.z.same clip.live,Finmap.mem_keys]
      generalize e.query.z = z at lk
      cases z <;> obtain ⟨_,r,_⟩ := lk <;> exact Finmap.mem_of_lookup_eq_some r
    exact ih tail _ m

theorem divider_order (src : LocalSearch.Stream h phy pool es xs)
    {f : Word → Point} (ord : (xs.map (label f)).Pairwise (fun a b => a.1 < b.1)) :
    (dividers xs).Nodup := by
  have same : xs.map (label f) = (dividers xs).map (fun i => f (.ptr i)) := by
    unfold dividers
    rw [List.map_map]
    exact List.map_congr_left fun e m => congrArg f (stream_keys src e m).1
  rw [same] at ord
  exact List.Nodup.of_map _ (ord.imp fun lt eq => lt.ne (congrArg Prod.fst eq))

theorem on_heap (src : LocalSearch.Stream h phy pool es xs)
    (inc : Seed.Contains phy h) :
    List.Disjoint (xs.map Event.slot) (dividers xs) ∧ ∀ i ∈ dividers xs, i ∈ h := by
  have mem (i) (m : i ∈ dividers xs) : i ∈ phy := by
    obtain ⟨e,n,rfl⟩ := List.mem_map.mp m
    exact (stream_keys src _ n).2.1
  constructor
  · intro i l r
    obtain ⟨e,n,rfl⟩ := List.mem_map.mp l
    exact (stream_keys src _ n).2.2 (mem _ r)
  intro i m
  obtain ⟨_,lk⟩ := Finmap.mem_iff.mp (mem _ m)
  exact Finmap.mem_of_lookup_eq_some (inc _ _ lk)

end Emit

end DCH.Unified.Merger.DisjointCoreTwoPhase
