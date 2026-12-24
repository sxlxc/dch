module
public import DCH.Unified.Merger.SpineCore.Access
public import DCH.Unified.Merger.SpineCore.GatherRun
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.SpineCore
open PointerMachine DCH.Merger DCH.Unified.JoinDelete
open DisjointCore PerturbCmp Filter
open TieBookWrapper (Heap Row Split Name volume)
open scoped Classical
open DisjointCoreWindow ArchivePath HeapFrame DisjointCoreFront
open FingerTree24Mut (Step)
namespace Extract

variable {x : Data} {h g k : Heap} {root : ℕ} {l xs r : List ℕ} {a b : Lists}

structure Unlinked (x : Data) (root : ℕ) (h k : Heap) (l xs r : List ℕ) : Prop where
  log : ∃ g, Trail (gap h l r) (archives x) g (outside (archives x) xs) ∧
    k = g.insert root (writeHeads (headerRow x) (outside (archives x) xs))
  chains : Chains k (outside (archives x) xs)
  path : line k (l ++ r)
  rootRow : k.lookup root = some (writeHeads (headerRow x) (outside (archives x) xs))
  keys : k.keys = h.keys
  same : ∀ i, i ≠ root → i ∉ both (archives x) → k.lookup i = h.lookup i

theorem gap_chains (ch : Chains h a) : Chains (gap h l r) a := by
  refine ⟨fun d => ?_,ch.unique⟩
  exact ⟨((ch.path d).1.update _ (.inl (by decide))).update _ (.inl (by decide)),
    ((ch.path d).2.update _ (.inl (by decide))).update _ (.inl (by decide))⟩

theorem gap_same (sub : l ++ r ⊆ both a) (i : ℕ) (m : i ∉ both a) :
    (gap h l r).lookup i = h.lookup i := by
  rw [gap,updField_lookup_ne _ _ (fun e => m (sub (List.mem_append_right _ (List.mem_of_head? e)))),
    updField_lookup_ne _ _ (fun e => m (sub (List.mem_append_left _ (List.mem_of_getLast? e))))]

theorem trail_line (tr : Trail g a h b) (path : line g l) : line h l := by
  induction tr with
  | start => exact path
  | cut _ _ _ ih =>
    exact ⟨(ih.1.update _ (.inl (by decide))).update _ (.inl (by decide)),
      (ih.2.update _ (.inl (by decide))).update _ (.inl (by decide))⟩

theorem outer_sub (rd : Ready x root h) (eq : addresses x = l ++ (xs ++ r)) :
    l ++ r ⊆ both (archives x) := by
  intro i n
  apply rd.sub
  rw [eq]
  simp only [List.mem_append] at n ⊢
  tauto

theorem unlinked (rd : Ready x root h) (eq : addresses x = l ++ (xs ++ r))
    (tr : Trail (gap h l r) (archives x) g (outside (archives x) xs)) :
    Unlinked x root h (g.insert root (writeHeads (headerRow x) (outside (archives x) xs))) l xs r := by
  have c := tr.chains (gap_chains rd.chains)
  have mem := Finmap.mem_keys.mpr (Finmap.mem_of_lookup_eq_some rd.header)
  have path := rd.walk
  have nd := rd.unique
  rw [eq] at path nd
  have cut := trail_line tr (cut_line path nd)
  have sub := outer_sub rd eq
  have save {ls : List ℕ} {j : Fin 10} (p : Walk g j ls) (s : ls ⊆ both (archives x)) (row : Row) :
      Walk (g.insert root row) j ls := by
    apply p.move
    intro i m _ lk
    exact ⟨_,(Finmap.lookup_insert_of_ne _ (show i ≠ root from fun e => rd.off (e ▸ s m))).trans lk,rfl⟩
  refine ⟨⟨g,tr,rfl⟩,⟨fun b => ?_,c.unique⟩,
    ⟨save cut.1 sub _,save cut.2 (fun _ m => sub (List.mem_reverse.mp m)) _⟩,Finmap.lookup_insert _,?_,?_⟩
  · have inc : outside (archives x) xs b ⊆ both (archives x) :=
      fun _ m => tr.sub (member_iff.mpr ⟨b,m⟩)
    exact ⟨save (c.path b).1 inc _,save (c.path b).2 (fun _ m => inc (List.mem_reverse.mp m)) _⟩
  · rw [keys_insert_eq,tr.keys,gap,updField_keys,updField_keys,Finset.insert_eq_of_mem mem]
  exact fun i ne m => (Finmap.lookup_insert_of_ne _ ne).trans ((tr.same i m).trans (gap_same sub i m))


end Extract

end DCH.Unified.Merger.SpineCore
