module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.IndexWrite
public import DCH.Unified.Merger.PhysMergerFinal.BackChain.SiteFrame
import Mathlib.Tactic

/-! A full pass over the selected endpoints fits whenever the sum of the original occupancy and the actual requested hits fits. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Finish
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreBack MergerBands
open TieBookWrapper (Heap Row)
open DisjointCoreCreate.Incident (Read)
open scoped Classical
set_option maxHeartbeats 600000
set_option maxRecDepth 4096
namespace Indexing

variable {M : Layout} {h g k : Heap} {i j n : ℕ} {r : Row} {z : SiteData} {d : Bool}
  {us vs : List Reindex.Update} {ss : List SiteData} {w : Word} {p q : ℕ → List Word}

def Pins (M : Layout) (h : Heap) (ss : List SiteData) :=
  ∀ z ∈ ss, ∀ d, Endpoint M h z d

theorem Pins.keep (a : Pins M h ss) (same : Steady M h g) : Pins M g ss :=
  fun z m d => (a z m d).keep same

theorem capacity.left (a : capacity M h (fun i => p i ++ q i)) :
    capacity M h p := by
  intro i
  have n := a i
  rw [List.length_append] at n
  omega

theorem path (a : Pins M h ss) (joins : Anchor.Path h ss)
    (fixed : ∀ z ∈ ss, ∀ i ∈ Anchor.siteRows z, ¬ M.mutable i)
    (cap : capacity M h (requests M ss)) :
    ∃ us, Reindex.Path h ss us ∧ Only M us ∧ Books M h (Reindex.apply h us) (requests M ss) := by
  induction ss generalizing h with
  | nil => exact ⟨[],.nil _,by simp [Only],Books.stay M h⟩
  | cons z ss ih =>
    have cur := a z List.mem_cons_self
    let two := fun i => writes M z false i ++ writes M z true i
    have cost : requests M (z::ss) = fun i => two i ++ requests M ss i := by
      funext i
      rw [requests,List.flatMap_cons];rfl
    rw [cost] at cap ⊢
    have here := capacity.left (p:=two) (q:=requests M ss) cap
    obtain ⟨us,lo,low,l⟩ := (cur false).run (capacity.left (q:=writes M z true) here)
    obtain ⟨vs,hi,high,r⟩ := ((cur true).keep (low.keeps h)).run (l.more here)
    have same := (low.keeps h).trans (high.keeps _)
    have tail : Pins M h ss := fun x m => a x (.tail _ m)
    have fixed' : ∀ x ∈ ss, ∀ i ∈ Anchor.siteRows x, ¬ M.mutable i :=
      fun x m => fixed x (.tail _ m)
    have rest := Anchor.Path.frame joins.2 (xs:=ss.toFinset.biUnion Anchor.siteRows)
      (g:=Reindex.apply (Reindex.apply h us) vs) (by
        intro i m
        obtain ⟨x,mx,mi⟩ := Finset.mem_biUnion.mp m
        exact same.2 i (fixed' x (List.mem_toFinset.mp mx) i mi)) (Finset.Subset.refl _)
    have nxt := same.read (cur false).stable joins.1.1.next
    obtain ⟨rs,more,off,book⟩ := ih (tail.keep same) rest fixed' ((l.seq r).more cap)
    refine ⟨_,.cons lo hi nxt more,(low.append high).append off,?_⟩
    rw [Reindex.apply,List.foldl_append,List.foldl_append]
    exact (l.seq r).seq book

end Indexing
end DCH.Unified.Merger.PhysMergerFinal.Finish
