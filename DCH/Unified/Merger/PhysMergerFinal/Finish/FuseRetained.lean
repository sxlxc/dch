module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.FuseResident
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
namespace Fuse
open DisjointCoreCreate
open Relabel (loc)
variable {x dst : Data} {root : ℕ} {h g base : Heap} {tab : IncidentTable}
  {u v : Loc} {d b : Bool} {z : SiteData} {e : BoundRec} {q : Line}

namespace Relabeled
variable (a : Relabeled x dst)

variable {gone cs : List Cut} {c : Cut} {us : List Loc}

theorem keep_discard (perm : (gone ++ cs).Perm (x.cuts d))
    (m : c ∈ x.cuts b) (off : c ∉ gone) : c ∈ (discard x d cs).cuts b := by
  by_cases p : d = b
  · subst b
    simp only [discard,ite_true]
    exact (List.mem_append.mp (perm.symm.subset m)).resolve_left off
  simpa only [discard,ite_eq_right p] using m

theorem from_discard (perm : (gone ++ cs).Perm (x.cuts d))
    (m : c ∈ (discard x d cs).cuts b) : c ∈ x.cuts b := by
  by_cases p : d = b
  · subst b
    simp only [discard,ite_true] at m
    exact perm.subset (List.mem_append_right _ m)
  simpa only [discard,ite_eq_right p] using m

theorem kept_clear (perm : (gone ++ cs).Perm (x.cuts d)) :
    (clear x d cs us).Retained gone := by
  constructor
  · intro b u m off
    rw [cleared_cuts]
    exact List.mem_map_of_mem (keep_discard perm m off)
  intro b u m
  rw [cleared_cuts] at m
  obtain ⟨k,mk,rfl⟩ := List.mem_map.mp m
  exact .inl ⟨_,from_discard perm mk,rfl⟩

theorem kept_add (r : a.Retained gone) (new_ : c.hitSites = noHits) :
    (a.trans (add dst d (dst.cuts d) c us)).Retained gone := by
  have e (b : Bool) : (discard dst d (dst.cuts d)).cuts b = dst.cuts b := by
    by_cases p : d = b
    · subst b;simp [discard]
    simp [discard,p]
  constructor
  · intro b u m off
    exact List.mem_append_right _ (List.mem_map_of_mem (show
      Relabel.cut a.tags u ∈ (discard dst d (dst.cuts d)).cuts b by
      rw [e];exact r.keep b u m off))
  intro b u m
  rcases List.mem_append.mp m with birth|old
  · right
    split at birth
    · exact (List.mem_singleton.mp birth) ▸ new_
    contradiction
  obtain ⟨k,mk,rfl⟩ := List.mem_map.mp old
  rw [e] at mk
  rcases r.from_old b k mk with ⟨v,mv,rfl⟩|eq
  · exact .inl ⟨_,mv,rfl⟩
  exact .inr eq

end Relabeled

open AdjacentRun
theorem AdjacentRun.Processed.kept {us : List Loc} {t : TieBookWrapper.Mem} {gone : List Cut}
    (p : Processed x h root d us dst g t gone) :
    ∃ a : Relabeled x dst, a.Retained gone := by
  rcases p.trace with ⟨_,rfl,rfl,_⟩|⟨cs,k,m,strip,install⟩
  · exact ⟨.refl _,fun _ _ hit _ => hit,fun _ _ hit => .inl ⟨_,hit,rfl⟩⟩
  have r := Relabeled.kept_clear (us:=us) strip.removed.order
  rcases install.born with ⟨_,rfl,_⟩|⟨l,mid,r',c,_,_,_,model,rfl,_⟩
  · exact ⟨_,r⟩
  obtain ⟨_,_,block⟩ := model.out.split
  exact ⟨_,Relabeled.kept_add _ r block.hits⟩

end Fuse

end DCH.Unified.Merger.PhysMergerFinal.Finish
