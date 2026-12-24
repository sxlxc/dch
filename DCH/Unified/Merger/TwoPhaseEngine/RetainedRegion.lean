module
public import DCH.Unified.Merger.TwoPhaseEngine.CandidateLayout
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.TwoPhaseEngine
open PointerMachine HeapFrame DCH.Merger
open DisjointCore DisjointCoreFront DisjointCoreTwoPhase CertRefine Fusion
open TieBookWrapper (Heap)
open scoped Classical

def payloadRows (z : SiteData) := descriptors z ++ z.storage.keys.toList

namespace Region
variable {h g f : Heap} {xs ys : List ℕ} {zs : List SiteData} {w : Word}

theorem partition (a : Region h f (xs ++ ys)) :
    ∃ rest, Region h rest xs ∧ Region rest f ys := by
  induction xs generalizing h with
  | nil =>
    exact ⟨h,⟨by simp,by simp,by simp,fun _ _ lk => lk⟩,a⟩
  | cons i xs ih =>
    rw [List.cons_append] at a
    obtain ⟨notin,unique⟩ := List.nodup_cons.mp a.unique
    have mem := (a.domain i).mpr (.inl List.mem_cons_self)
    obtain ⟨r,lk⟩ := Finmap.mem_iff.mp mem
    have off := a.free i List.mem_cons_self
    have er : Region (h.erase i) f (xs ++ ys) := by
      refine ⟨unique,fun _ m => a.free _ (.tail _ m),?_,?_⟩
      · intro j
        rw [Finmap.mem_erase,a.domain,List.mem_cons]
        by_cases eq : j = i
        · simp [eq,notin,off]
        simp [eq]
      intro j row rd
      rw [Finmap.lookup_erase_ne (show j ≠ i from fun e => off (e ▸ Finmap.mem_of_lookup_eq_some rd))]
      exact a.keep _ _ rd
    obtain ⟨rest,left,right⟩ := ih er
    have same : (h.erase i).insert i r = h := by
      apply Finmap.ext_lookup
      intro j
      by_cases eq : j = i
      · subst j;rw [Finmap.lookup_insert,lk]
      rw [Finmap.lookup_insert_of_ne _ eq,Finmap.lookup_erase_ne eq]
    exact ⟨rest,same ▸ left.insert Finmap.notMem_erase_self r,right⟩

theorem retain (held : Retained g .nil h w zs)
    (a : Region g f (zs.flatMap payloadRows ++ xs)) :
    Region h f (zs.flatMap SiteData.ids ++ xs) := by
  induction held generalizing xs with
  | nil => exact a
  | @cons k u zs z p prior _ off ih =>
    rw [List.flatMap_cons,List.append_assoc] at a ⊢
    have step := (ih a.swap).swap.insert off (siteRow z p u)
    rw [site_parts,List.cons_append,List.append_assoc]
    simpa only [payloadRows,List.append_assoc] using step

end Region
end DCH.Unified.Merger.TwoPhaseEngine
