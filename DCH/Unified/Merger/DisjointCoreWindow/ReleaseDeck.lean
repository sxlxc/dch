module
public import DCH.Unified.Merger.DisjointCoreWindow.ReleaseBank
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreWindow
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront PerturbCmp
open TieBookWrapper (Heap Row Split Name volume)
open scoped Classical

open ArchivePath
namespace CutList

variable {h f : Heap} {s : Store R_win 10} {r : ℕ} {d : Bool} {l u cs : List Cut} {c : Cut}

theorem Deck.other (a : Deck h r d (l ++ c::u)) (b : Deck h r (!d) cs)
    (dis : List.Disjoint ((l ++ c::u).flatMap Cut.ids) (cs.flatMap Cut.ids)) :
    Deck (drop h r d l c u) r (!d) cs := by
  refine b.move (fun i m => away (i:=i) (r:=r) (l:=l) (u:=u) (c:=c) (fun e => (List.nodup_cons.mp b.distinct).1 (e ▸ m))
    (fun n => dis n m) d) ?_
  obtain ⟨row,rd,hd⟩ := b.header
  have off := (List.nodup_cons.mp a.unique).1
  rw [List.map_append,List.map_cons] at off
  have ne : r ≠ c.addr := fun e => off (by simp [e])
  have n := a.split_ids.2.2 r List.mem_cons_self
  simp [Cut.ids] at n
  rw [drop,unlinkedCut,Finmap.lookup_erase_ne n.2.2,Finmap.lookup_erase_ne n.2.1,
    erasedHead,Finmap.lookup_erase_ne ne,updField_lookup_ne _ _
    (fun e => off (List.mem_append_right _ (.tail _ (List.mem_of_head? e))))]
  unfold bypassCut
  split
  · have diff : cutHeadField (!d) ≠ cutHeadField d := by cases d <;> decide
    exact ⟨_,updField_lookup_self _ _ rd,(Function.update_of_ne diff ..).trans hd⟩
  next i e =>
    have n : i ≠ r := fun eq => off (List.mem_append_left _ (eq ▸ List.mem_of_getLast? e))
    exact ⟨_,(updField_lookup_ne _ _ (mt Option.some.inj n)).trans rd,hd⟩

theorem choose_field (a : Deck h r d (l ++ c::u)) (b : Deck h r (!d) cs)
    (dis : List.Disjoint ((l ++ c::u).flatMap Cut.ids) (cs.flatMap Cut.ids))
    {row : Row} (rd : h.lookup r = some row) (g : Heap) :
    drop g r (decide (Word.ptr c.addr ≠ row 6)) l c u = drop g r d l c u := by
  cases l with
  | cons z zs =>
    unfold drop unlinkedCut erasedHead bypassCut
    cases e : ((z::zs).map Cut.addr).getLast? with
    | none => simp at e
    | some => rfl
  | nil =>
    cases d
    · obtain ⟨_,lk,hd⟩ := a.header
      rw [rd] at lk;cases lk
      change row 6 = .ptr c.addr at hd
      simp [hd]
    obtain ⟨_,lk,hd⟩ := b.header
    rw [rd] at lk;cases lk
    change row 6 = front (cs.map Cut.addr) at hd
    have diff : Word.ptr c.addr ≠ row 6 := by
      rw [hd]
      intro eq
      apply dis ((Cut.addr_sub _).subset (by simp : c.addr ∈ ([] ++ c::u).map Cut.addr))
      apply (Cut.addr_sub cs).subset
      cases cs with
      | nil => contradiction
      | cons z zs => exact List.mem_cons.mpr (.inl (Word.ptr.inj eq))
    rw [decide_eq_true diff]

theorem Deck.release (a : Deck h r d (l ++ c::u)) (b : Deck h r (!d) cs)
    (dis : List.Disjoint ((l ++ c::u).flatMap Cut.ids) (cs.flatMap Cut.ids))
    (sp : Split s.heap h f) (cur : s.reg (win 46) = .ptr c.addr)
    (root : s.reg (win 31) = .ptr r) :
    ∃ t g, releaseQueuedCut.Runs s t 28 s.size ∧ Split t.heap g f ∧
      Deck g r d (l ++ u) ∧ Deck g r (!d) cs ∧ c.addr ∉ t.heap ∧ t.size + 3 = s.size ∧
      t.heap.keys = c.eraseKeys s.heap.keys ∧ (∀ j, t.reg (win j) = s.reg (win j)) ∧
      ∀ i, i ≠ r → i ∉ (l ++ c::u).flatMap Cut.ids → g.lookup i = h.lookup i := by
  obtain ⟨_,rd,_⟩ := a.header
  have w := a.forward
  rw [List.map_append,List.map_cons] at w
  have mem (i) (m : i ∈ l.map Cut.addr ++ c.addr :: u.map Cut.addr) : i ∈ s.heap := by
    rw [sp.eq];exact Finmap.mem_union.mpr (.inl (w.member m))
  obtain ⟨left,right⟩ := a.points c (by simp)
  obtain ⟨t,go,hp,keys,gone,sz,keep⟩ :=
    releaseQueuedCut_runs cur root (sp.read rd) (sp.read (a.read (l:=l) (u:=u) (c:=c) rfl))
      (fun i e => mem i (List.mem_append_left _ (List.mem_of_getLast? e)))
      (fun i e => mem i (List.mem_append_right _ (.tail _ (List.mem_of_head? e))))
      a.split_ids.1 (Finmap.mem_of_lookup_eq_some (sp.read left)) (Finmap.mem_of_lookup_eq_some (sp.read right))
  change t.heap = drop s.heap r _ l c u at hp
  rw [choose_field a b dis rd] at hp
  exact ⟨t,_,go,hp.symm ▸ a.frame sp,a.erase,a.other b dis,gone,sz,keys,keep,
    fun _ hr off => away hr off d⟩

end CutList

end DCH.Unified.Merger.DisjointCoreWindow
