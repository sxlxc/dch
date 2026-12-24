module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.OwnerPatchWrite
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Finish
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreBack DisjointCoreFront DisjointCoreWindow PerturbCmp Filter
open SpineCore SpineBack MergerBands
open DCH.JoinDelete.Physical (Directory)
open TieBookWrapper (Heap Name Split volume values delivered)
open scoped Classical
open Start.Launch (StageWidth Report Register Refreshed)
set_option maxRecDepth 4096
set_option maxHeartbeats 800000
namespace OwnerPatch
open Start.Ticket (caption atEnd Eligible Captured)
open TieBookWrapper (Row)
variable {s t : Bank} {v : Saved} {g h f : Heap} {i : ℕ} {d : Bool} {j : Fin 6} {x : Data}

abbrev Map := Key → ℕ
variable {dest : Map} {ps : List Key} {p : Key}

def hit (v : Saved) (dest : Map) (ps : List Key) (i : ℕ) :=
  ∃ p ∈ ps, enabled v p ∧ dest p = i

structure Effect (h g : Heap) (v : Saved) (dest : Map) (ps : List Key) : Prop where
  keys : g.keys = h.keys
  off : ∀ i, ¬ hit v dest ps i → g.lookup i = h.lookup i
  wrote : ∀ i, hit v dest ps i → ∃ p ∈ ps, enabled v p ∧ dest p = i ∧
    ∃ r q, h.lookup i = some r ∧ g.lookup i = some q ∧ q 6 = v (caption p.2 2) ∧
      q 7 = v (caption p.2 3) ∧ ∀ j : Fin 10, j ≠ 6 → j ≠ 7 → q j = r j

theorem idle (h : Heap) (off : ∀ i, ¬hit v dest ps i) : Effect h h v dest ps :=
  ⟨rfl,fun _ _ => rfl,fun i m => (off i m).elim⟩

theorem Effect.record (a : Effect h g v dest ps) {i : ℕ} {r : Row} (m : h.lookup i = some r) :
    ∃ q, g.lookup i = some q ∧ ∀ j : Fin 10, j ≠ 6 → j ≠ 7 → q j = r j := by
  by_cases event : hit v dest ps i
  · obtain ⟨_,_,_,_,_,_,lk,rd,_,_,same⟩ := a.wrote _ event
    cases Option.some.inj (lk.symm.trans m)
    exact ⟨_,rd,same⟩
  exact ⟨_,(a.off _ event).trans m,fun _ _ _ => rfl⟩

theorem Effect.join {h' : Heap} {qs : List Key} (a : Effect h g v dest ps)
    (b : Effect g h' v dest qs) : Effect h h' v dest (ps ++ qs) := by
  have sum (i) : hit v dest (ps ++ qs) i ↔ hit v dest ps i ∨ hit v dest qs i := by
    simp only [hit,List.mem_append]
    grind
  refine ⟨b.keys.trans a.keys,?_,?_⟩
  · intro i no
    exact (b.off _ fun e => no ((sum i).mpr (.inr e))).trans (a.off _ fun e => no ((sum i).mpr (.inl e)))
  intro i hit_
  by_cases e : hit v dest qs i
  · obtain ⟨p,m,en,dst,r,q,lk,rd,l,r',same⟩ := b.wrote i e
    have mem := Finmap.mem_keys.mpr (Finmap.mem_of_lookup_eq_some lk)
    rw [a.keys,Finmap.mem_keys] at mem
    obtain ⟨_,orig⟩ := Finmap.mem_iff.mp mem
    obtain ⟨_,old,eq⟩ := a.record orig
    cases Option.some.inj (old.symm.trans lk)
    exact ⟨p,List.mem_append_right _ m,en,dst,_,_,orig,rd,l,r',
      fun j n m => (same _ n m).trans (eq _ n m)⟩
  obtain ⟨p,m,en,dst,r,q,lk,rd,rest⟩ := a.wrote i (((sum i).mp hit_).resolve_right e)
  exact ⟨p,List.mem_append_left _ m,en,dst,r,q,lk,(b.off _ e).trans rd,rest⟩

theorem updated (ok : enabled v p) (mem : dest p ∈ h) :
    Effect h (copy h (dest p) (v (caption p.2 2)) (v (caption p.2 3))) v dest [p] := by
  refine ⟨by simp [copy],?_,?_⟩
  · intro i miss
    have ne : some (dest p) ≠ some i := fun eq =>
      miss ⟨p,List.mem_cons_self,ok,Option.some.inj eq⟩
    simp only [copy,updField_lookup_ne _ _ ne]
  intro i m
  obtain ⟨w,hw,_,rfl⟩ := m
  obtain rfl := List.mem_singleton.mp hw
  obtain ⟨r,rd⟩ := Finmap.mem_iff.mp mem
  refine ⟨_,List.mem_cons_self,ok,rfl,_,_,rd,
    updField_lookup_self _ _ (updField_lookup_self _ _ rd),?_,?_,?_⟩
  · simp
  · simp
  intro j a b
  simp [a,b]

end OwnerPatch

end DCH.Unified.Merger.PhysMergerFinal.Finish
