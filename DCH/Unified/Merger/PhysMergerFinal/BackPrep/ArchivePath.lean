module
public import DCH.Unified.Merger.PhysMergerFinal.BackPrep.ArchiveLink
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.BackPrep
open PointerMachine DCH.Unified.JoinDelete DisjointCore DisjointCoreBack
open DisjointCoreWindow.ArchivePath (Walk)
open TieBookWrapper (Heap)

private theorem walkAppend {h : Heap} {j : Fin 10} {l r : List ℕ}
    (left : Walk h j l) (right : Walk h j r) (nd : (l ++ r).Nodup) :
    Walk (updField h l.getLast? j (front r)) j (l ++ r) := by
  induction l with
  | nil => exact right
  | cons i is ih =>
    obtain ⟨⟨row,lk,head⟩,tail⟩ := left
    obtain ⟨off,unique⟩ := List.nodup_cons.mp nd
    cases is with
    | nil =>
      refine ⟨⟨_,updField_lookup_self _ _ lk,Function.update_self ..⟩,?_⟩
      apply right.update
      exact .inr fun k m e => off (List.mem_append_right _ ((show i = k from Option.some.inj e) ▸ m))
    | cons k ks =>
      have last : (i::k::ks).getLast? = (k::ks).getLast? := by simp
      rw [last]
      have ne : (k::ks).getLast? ≠ some i := fun e =>
        off (List.mem_append_left _ (List.mem_of_getLast? e))
      exact ⟨⟨row,(updField_lookup_ne _ _ ne).trans lk,head⟩,ih tail unique⟩

theorem linkHeap_forward {h : Heap} {l r : List ℕ}
    (left : Walk h 1 l) (right : Walk h 1 r) (nd : (l ++ r).Nodup) :
    Walk (linkHeap h l r) 1 (l ++ r) := by
  cases l with
  | nil => exact right
  | cons i is =>
    cases r with
    | nil => simpa [linkHeap] using left
    | cons k ks => exact (walkAppend left right nd).update (p:=some k) (k:=0) _ (.inl (by decide))

end DCH.Unified.Merger.PhysMergerFinal.BackPrep
