module
public import DCH.Unified.Merger.DisjointCoreWindow.DropPivot
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreWindow
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront PerturbCmp
open TieBookWrapper (Heap Row Split Name volume)
open scoped Classical

open DCH.JoinDelete.Physical (Directory)
open InitLane

theorem back_cache {D : Directory} {b : Bool} {k : Heap} {w : Word} {vs : List Loc}
    (back : Back D b k w vs) (v : Loc) (mv : v ∈ vs) :
    k.lookup v.cache = some (cacheRow v) ∧ v.cache ∉ vs.map Loc.addr := by
  induction back with
  | nil => contradiction
  | @add h w u us prior cache fresh _ _ _ ih =>
    rcases List.mem_cons.mp mv with rfl|m
    · have ne : v.cache ≠ v.addr := fun e => fresh (Finmap.mem_insert.mpr (.inl e.symm))
      exact ⟨(Finmap.lookup_insert_of_ne _ ne).trans (Finmap.lookup_insert _),
        fun q => (List.mem_cons.mp q).elim ne (fun hit => cache (prior.names.2 _ hit))⟩
    obtain ⟨lk,off⟩ := ih m
    have mem := Finmap.mem_of_lookup_eq_some lk
    have nc : v.cache ≠ u.cache := fun e => cache (e ▸ mem)
    have na : v.cache ≠ u.addr := fun e => fresh (Finmap.mem_insert.mpr (.inr (e ▸ mem)))
    rw [Finmap.lookup_insert_of_ne _ na,Finmap.lookup_insert_of_ne _ nc]
    exact ⟨lk,fun e => (List.mem_cons.mp e).elim na off⟩

end DCH.Unified.Merger.DisjointCoreWindow
