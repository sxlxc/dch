module

public import DCH.Unified.Merger.FingerTree24SplitJoin.Unbridge
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.FingerTree24SplitJoin

open PointerMachine HeapFrame FingerTree FingerTree.Code.Flow
open FingerTree24 FingerTree24Mut
open scoped Classical

/-- Partitioning the ownership proof does not copy any physical rows. -/
theorem partition_rows {a : Rows} {xs ys : List ℕ} (nd : (xs ++ ys).Nodup)
    (keys : a.keys = (xs ++ ys).toFinset) :
    ∃ b c : Rows, a = b ∪ c ∧ b.Disjoint c ∧ b.keys = xs.toFinset ∧ c.keys = ys.toFinset := by
  induction xs generalizing a with
  | nil => exact ⟨∅,a,by simp,by intro i hi; exact (Finmap.notMem_empty hi).elim,by simp,keys⟩
  | cons x xs ih =>
    rw [List.cons_append, List.nodup_cons] at nd
    rw [List.cons_append, List.toFinset_cons] at keys
    have hx : x ∈ a := Finmap.mem_keys.mp (by rw [keys]; simp)
    obtain ⟨row,hl⟩ := Finmap.mem_iff.mp hx
    have ke : (a.erase x).keys = (xs ++ ys).toFinset := by
      rw [Finmap.keys_erase,keys,Finset.erase_insert (by simpa using nd.1)]
    obtain ⟨b,c,e,d,kb,kc⟩ := ih nd.2 ke
    have db : (cell x row).Disjoint (a.erase x) := by
      intro i hi
      rw [cell_mem] at hi
      subst i
      exact Finmap.notMem_erase_self
    have eq : a = cell x row ∪ a.erase x := by
      rw [Finmap.union_comm_of_disjoint db]
      exact (Finmap.erase_union_singleton _ _ _ hl).symm
    rw [e] at db eq
    refine ⟨cell x row ∪ b,c,by rw [Finmap.union_assoc,← eq],
      (Finmap.disjoint_union_left ..).mpr ⟨((Finmap.disjoint_union_right ..).mp db).2,d⟩,
      ?_,kc⟩
    rw [Finmap.keys_union,kb,List.toFinset_cons]
    ext i
    simp [Finmap.mem_keys, cell_mem]

variable {A B : ℕ} {l : NTree A} {r : NTree B} {m : Item} {a f : Rows}

theorem Cutting.levels (j : Cutting l m r (min A B + 1) a f) (i : ℕ) :
    DLLAt a (l.levelAt i) ∧ DLLAt a (r.levelAt i) := by
  by_cases hi : i < min A B + 1
  · exact j.done i hi
  have d := j.todo i (by omega)
  have emp : DLLAt a [] := by intro k hk; simp at hk
  rcases (show A < i ∨ B < i by omega) with h | h
  · rw [l.levelAt_gt h,List.nil_append] at d
    exact ⟨by rwa [l.levelAt_gt h],d⟩
  · rw [r.levelAt_gt h,List.append_nil] at d
    exact ⟨d,by rwa [r.levelAt_gt h]⟩

/-- Sever the item chain immediately before the separator. Its existing
next link is retained for insertion at the front of the second tree. -/
theorem Cutting.separate (j : Cutting l m r (min A B + 1) a f) {g : Reg}
    {x : ℕ} (gx : g reg21 = .ptr x) (gm : g rItem = .ptr m.addr)
    (gn : g rNull = .nil) (last : l.allItemAddrs.getLast? = some x) :
    ∃ b c : Rows, (sever reg21 rItem).exec ⟨g,a ∪ f⟩ = some ⟨g,b ∪ c ∪ f⟩ ∧
      b.Disjoint c ∧ (b ∪ c).Disjoint f ∧
      Tree24Model l.rootAddr l.inOrder l.credit b ∧ Head r m c := by
  obtain ⟨nl,nr,ml,mr,sep⟩ := j.parts
  have mx := List.mem_of_getLast? last
  have mx' : x ∈ l.allAddrs := List.mem_append_left _ mx
  have nd : (l.allAddrs ++ m.addr :: r.allAddrs).Nodup := by
    simpa [together] using j.nd
  have ny := (List.nodup_append.mp nd).2.1
  have n : (l.allItemAddrs ++ m.addr :: r.allItemAddrs).Nodup := by
    refine List.nodup_append.mpr ⟨(List.nodup_append.mp nl).1,
      List.nodup_cons.mpr ⟨fun h => mr (List.mem_append_left _ h),(List.nodup_append.mp nr).1⟩,?_⟩
    intro u hu v hv
    exact (List.nodup_append.mp nd).2.2 _ (List.mem_append_left _ hu) _
      ((List.mem_cons.mp hv).imp_right (fun h => List.mem_append_left _ h) |> List.mem_cons.mpr)
  have items : DLLAt a (l.allItemAddrs ++ m.addr :: r.allItemAddrs) := by
    simpa [sequenceOf,NTree.allItemAddrs] using j.items
  obtain ⟨z,ex,dz,ch,dl,dr⟩ := sever_exec j.disj gx gm gn last rfl n items
  obtain ⟨b,c,rfl,d,kb,kc⟩ := partition_rows nd (ch.keys.trans (by simpa [together] using j.keys))
  have ble {i} (hi : i ∈ l.allAddrs) : b.lookup i = (b ∪ c).lookup i :=
    (Finmap.lookup_union_left (Finmap.mem_keys.mp (by rw [kb]; exact List.mem_toFinset.mpr hi))).symm
  have cle {i} (hi : i ∈ m.addr :: r.allAddrs) : c.lookup i = (b ∪ c).lookup i := by
    rw [Finmap.union_comm_of_disjoint d]
    exact (Finmap.lookup_union_left (Finmap.mem_keys.mp (by rw [kc]; exact List.mem_toFinset.mpr hi))).symm
  have sort : List.Pairwise (· < ·) ((l.inOrder ++ m :: r.inOrder).map Item.key) := by
    simpa [sequenceOf] using j.sorted
  rw [List.map_append,List.pairwise_append] at sort
  refine ⟨b,c,ex,d,dz,⟨A,l,rfl,rfl,nl,sort.1,kb,?_,?_,?_,rfl⟩,ny,kc,?_,?_,?_,?_⟩
  · exact j.left.congr fun i hi => agreeStruct_trans (ch.structural i) (agreeStruct_of_lookup_eq (ble hi))
  · exact dllAt_of_lookup_eq_on dl fun _ hi => ble (List.mem_append_left _ hi)
  · intro i _
    refine dllAt_of_lookup_eq_on (j.levels i).1 ?_
    intro y hy
    have mem : y ∈ l.allAddrs := List.mem_append_right _ (node_mem hy)
    exact (ble mem).trans (ch.other _ (nodup_ne_of_mem_lr nl mx (node_mem hy)).symm
      (fun e => ml (e ▸ mem)))
  · exact j.right.congr fun i hi => agreeStruct_trans (ch.structural i)
      (agreeStruct_of_lookup_eq (cle (List.mem_cons_of_mem _ hi)))
  · exact j.mid.imp fun _ h => h.congr (agreeStruct_trans (ch.structural _)
      (agreeStruct_of_lookup_eq (cle (List.mem_cons_self ..))))
  · refine dllAt_of_lookup_eq_on dr fun i hi => cle ?_
    exact List.mem_cons.mpr ((List.mem_cons.mp hi).imp_right fun h => List.mem_append_left _ h)
  · intro i
    refine dllAt_of_lookup_eq_on (j.levels i).2 ?_
    intro y hy
    have mem : y ∈ r.allAddrs := List.mem_append_right _ (node_mem hy)
    exact (cle (List.mem_cons_of_mem _ mem)).trans (ch.other _ (sep _ mx' _ mem).symm
      (fun e => mr (e ▸ mem)))
