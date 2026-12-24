module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.ArchiveReturn
import Mathlib.Tactic

/-! Joining two disjoint archive chains preserves the forward and reverse order. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Finish
open PointerMachine HeapFrame DCH.Unified.JoinDelete DisjointCore DisjointCoreBack
open TieBookWrapper (Heap Row Split)
open GuardWindowBridge.Schedule
open FingerTree24Mut (Step)
open scoped Classical
open _root_.DCH.Unified.Merger.PhysMergerFinal.Finish.Normal (Predecessors)
open DisjointCoreWindow.ArchivePath (Walk Both)
variable {h g : Heap} {p : Word} {l r : List ℕ}


namespace Previous
open BackPrep (linkHeap)
theorem walkAppend {h : Heap} {j : Fin 10} {l r : List ℕ}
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


theorem back_append (a : Walk h 0 l.reverse) (b : Walk h 0 r.reverse)
    (nd : (l ++ r).Nodup) :
    Walk (updField h r.head? 0 (optPtr l.getLast?)) 0 (l ++ r).reverse := by
  have nd' := List.nodup_reverse.mpr nd
  rw [List.reverse_append] at nd' ⊢
  have dir := walkAppend b a nd'
  rw [front,List.head?_reverse,List.getLast?_reverse] at dir
  exact dir

theorem back_link (a : Walk h 0 l.reverse) (b : Walk h 0 r.reverse) (nd : (l ++ r).Nodup) :
    Walk (linkHeap h l r) 0 (l ++ r).reverse := by
  cases l with
  | nil => exact b
  | cons i is =>
    cases r with
    | nil => simpa [linkHeap] using a
    | cons k ks =>
      exact back_append (a.update _ (.inl (by decide : (0 : Fin 10) ≠ 1)))
        (b.update _ (.inl (by decide))) nd

theorem head_update {j : Fin 10} (w : Walk h j l.reverse) :
    updField h l.head? j .nil = h := by
  cases l with
  | nil => rfl
  | cons i is =>
    rw [List.reverse_cons] at w
    obtain ⟨q,lk,eq⟩ := w.head
    change q j = .nil at eq
    simp only [List.head?_cons,updField,lk,←eq,Function.update_eq_self]
    apply Finmap.ext_lookup
    intro n
    by_cases e : n = i
    · rw [e,Finmap.lookup_insert,lk]
    exact Finmap.lookup_insert_of_ne _ e

theorem adjust {j : Fin 10} (off1 : (1 : Fin 10) ≠ j) (off0 : (0 : Fin 10) ≠ j)
    (root : ℕ) (a : Both h l) (b : Both h r) (nd : (l ++ r).Nodup) :
    let ends : Ends := ⟨root,none,r.head?,l.head?,l.getLast?⟩
    Both (ends.patch j h) (l ++ r) := by
  intro ends
  have next : ends.right = l.getLast? := by cases l <;> rfl
  have rhs := back_append a.2 b.2 nd
  have hd : updField (updField h r.head? 0 (optPtr l.getLast?)) l.head? 0 .nil =
      updField h r.head? 0 (optPtr l.getLast?) := by
    refine head_update (a.2.update _ (.inr ?_))
    intro i m e
    exact (List.nodup_append.mp nd).2.2 _ (List.mem_reverse.mp m) _ (List.mem_of_head? e) rfl
  rw [Ends.patch,next]
  change Both (updField (updField (updField (updField h r.head? 0 (optPtr l.getLast?))
    l.head? 0 .nil) l.getLast? 1 (front r)) ends.top j (optPtr ends.left)) _
  rw [hd]
  exact ⟨(walkAppend (a.1.update _ (.inl (by decide))) (b.1.update _ (.inl (by decide)))
    nd).update _ (.inl off1),(rhs.update _ (.inl (by decide))).update _ (.inl off0)⟩

end Previous

end DCH.Unified.Merger.PhysMergerFinal.Finish
