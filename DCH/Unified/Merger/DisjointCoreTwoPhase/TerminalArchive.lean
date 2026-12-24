module
public import DCH.Unified.Merger.DisjointCoreTwoPhase.TerminalChain
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreTwoPhase
open PointerMachine HeapFrame DCH.Merger DisjointCore DisjointCoreFront CertRefine
open TieBookWrapper (Heap Row Split)
open Engine Fusion Dispatch
open scoped Classical

namespace Phase

def sealEmpty (z : SiteData) := Archive.suspend z .nil 0 ∅

structure ArchiveState (s t : State) (xs : List SiteData) (b : Queue) : Prop where
  order : b.done.reverse ++ b.todo.map sealEmpty = xs.map sealEmpty
  distinct : (b.done.flatMap SiteData.ids ++ b.todo.flatMap SiteData.ids).Nodup
  pending : ∀ z ∈ b.todo, z.storage = ∅ ∧
    ∀ l, l ∈ z.lo.line ∨ l ∈ z.hi.line → t.heap.lookup l.addr = some (lineRow l)
  stored : Linked t.heap b.done
  keys : t.heap.keys = s.heap.keys
  frame : ∀ i ∉ b.done.flatMap SiteData.ids, ∀ row, s.heap.lookup i = some row → t.heap.lookup i = some row

variable {s u v t : State} {xs : List SiteData} {b : Queue} {z : SiteData}

theorem keep_keys (sz : v.size ≤ u.size)
    (hd : z.addr ∈ v.heap)
    (lo : v.heap.lookup z.lo.addr = some (boundRow z.lo))
    (hi : v.heap.lookup z.hi.addr = some (boundRow z.hi))
    (keep : ∀ i, outsideSite z i → ∀ row, u.heap.lookup i = some row → v.heap.lookup i = some row) :
    v.heap.keys = u.heap.keys := by
  symm
  apply Finset.eq_of_subset_of_card_le _ sz
  intro i m
  apply Finmap.mem_keys.mpr
  by_cases a : i = z.addr
  · subst i;exact hd
  by_cases c : i = z.lo.addr
  · subst i;exact Finmap.mem_of_lookup_eq_some lo
  by_cases d : i = z.hi.addr
  · subst i;exact Finmap.mem_of_lookup_eq_some hi
  obtain ⟨row,lk⟩ := Finmap.mem_iff.mp (Finmap.mem_keys.mp m)
  exact Finmap.mem_of_lookup_eq_some (keep _ ⟨a,c,d⟩ _ lk)

theorem FinalQueue.archive (queue : FinalQueue s xs)
    (start : saved s (arg 3) = .nil)
    (data0 : ∀ z ∈ xs, z.storage = ∅ ∧
      ∀ l, l ∈ z.lo.line ∨ l ∈ z.hi.line → s.heap.lookup l.addr = some (lineRow l))
    (seen : Reach s xs t b) : ArchiveState s t xs b := by
  induction seen with
  | base => exact ⟨rfl,queue.distinct,data0,.nil,rfl,fun _ _ _ lk => lk⟩
  | @step u v y z p q l r w tail done a c sites spent _ prior data pop out _ ih =>
    have cur := (queue.state prior).1
    obtain ⟨tag,_,items,_⟩ := cur.cells _ List.mem_cons_self
    rw [tag] at out ⊢
    have sz := (cur.advance data pop out).2.1
    obtain ⟨emp,lines⟩ := ih.pending z List.mem_cons_self
    have nd : (done.flatMap SiteData.ids ++ (z::tail).flatMap SiteData.ids).Nodup := ih.distinct
    rw [List.flatMap_cons,← List.append_assoc] at nd
    have swap := (List.perm_append_comm.append_right (tail.flatMap SiteData.ids)).nodup_iff.mp nd
    rw [List.append_assoc,List.nodup_append] at swap
    have ndz := swap.1
    rw [ids_eq,List.nodup_cons,List.nodup_cons,List.nodup_cons] at ndz
    cases out with
    | terminal _ _ _ eq _ _ _ _ row lo hi tree _ _ frame =>
      subst_vars
      have keep (i) (far : outsideSite z i) (rr) (read : u.heap.lookup i = some rr) :
          v.heap.lookup i = some rr := by
        apply frame i far
        rw [pop.heap,Finmap.lookup_insert_of_ne _ far.1];exact read
      have other : ReadsOn u.heap v.heap (done.flatMap SiteData.ids ++ tail.flatMap SiteData.ids) := by
        intro i m
        have ne (j) (hj : j ∈ z.ids) := (swap.2.2 j hj i m).symm
        exact keep _ ⟨ne _ (by simp [ids_eq]),ne _ (by simp [ids_eq]),ne _ (by simp [ids_eq])⟩
      have read (ll) (m : ll ∈ z.lo.line ∨ ll ∈ z.hi.line) :
          v.heap.lookup ll.addr = some (lineRow ll) := by
        have hx := aux_line m
        exact keep _ ⟨fun e => ndz.1 (.tail _ (.tail _ (e ▸ hx))),
          fun e => ndz.2.1 (.tail _ (e ▸ hx)),fun e => ndz.2.2.1 (e ▸ hx)⟩ _ (lines _ m)
      have cursor : saved y (arg 3) = front (done.map SiteData.addr) := by
        rw [pop.bank]
        simp (disch := apply slots_ne;decide) only [reg_saved,Phase.ready,Store.put,Function.update_of_ne]
        exact prior.cursor start
      rw [cursor] at row
      refine ⟨?_,?_,?_,.cons row ⟨⟨lo,fun ll m => read ll (.inl m)⟩,
        ⟨hi,fun ll m => read ll (.inr m)⟩,?_,rfl,⟨_,tree,.inl rfl⟩⟩
        (ih.stored.move (fun _ m => other _ (List.mem_append_left _ m))),
        (keep_keys (z:=z) sz (Finmap.mem_of_lookup_eq_some row) lo hi keep).trans ih.keys,?_⟩
      · change (sealEmpty z :: done).reverse ++ tail.map sealEmpty = _
        rw [List.reverse_cons,List.append_assoc];exact ih.order
      · change ((sealEmpty z :: done).flatMap SiteData.ids ++ tail.flatMap SiteData.ids).Nodup
        have same : (sealEmpty z).ids = z.ids := by simp [SiteData.ids,sealEmpty,Archive.suspend,SiteData.install,emp]
        rw [List.flatMap_cons,same,List.append_assoc,List.nodup_append];exact swap
      · intro x m
        obtain ⟨e,f⟩ := ih.pending x (.tail _ m)
        refine ⟨e,fun ll mem => other _ (List.mem_append_right _ (List.mem_flatMap.mpr
          ⟨x,m,by rw [ids_eq];exact .tail _ (.tail _ (.tail _ (aux_line mem)))⟩)) _ (f ll mem)⟩
      · intro i rr lk
        change (∅ : Heap).lookup i = some rr at lk
        simp at lk
      intro i m rr lk
      change i ∉ (sealEmpty z :: done).flatMap SiteData.ids at m
      simp only [List.flatMap_cons,List.mem_append,not_or,ids_eq,List.mem_cons] at m
      exact keep _ ⟨m.1.1,m.1.2.1,m.1.2.2.1⟩ _ (ih.frame _ m.2 _ lk)

end Phase

end DCH.Unified.Merger.DisjointCoreTwoPhase
