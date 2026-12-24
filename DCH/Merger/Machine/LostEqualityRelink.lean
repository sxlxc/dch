module

public import DCH.Merger.Machine.LostEqualityPositions

/-! Relink an emitted replacement interval to the old prefix and suffix
with a single write. The predecessor is determined from the indexed
left boundary, including the archive-start sentinel. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace.EqualityIndex
open PointerMachine FingerTree.Code SourceSplice SharedHandle BridgeCode
open scoped Classical

theorem predecessor_mem (head : ℕ) (xs : List SiteRow) : predecessor head xs∈head::xs.map SiteRow.addr := by
  induction xs generalizing head with
  | nil => exact List.mem_cons_self
  | cons v vs ih => exact .tail _ (ih v.addr)

theorem SiteRow.relinked {h k : Storage} {z : SiteRow} {was next} (old : z.Stored h was)
    (fr : ∀a f,f≠1 → read k a f=read h a f) (rd : read k z.addr 1=some next) : z.Stored k next := by
  have copy {e : EndRow} (end_ : e.Stored h) : e.Stored k := by
    obtain ⟨den,pos,num,d⟩ := end_.column
    exact ⟨⟨den,pos,(fr _ _ (by decide)).trans num,(fr _ _ (by decide)).trans d⟩,
      fun g => (fr _ _ (by cases g <;> decide)).trans (end_.shells g)⟩
  refine ⟨rd,(fr _ 0 (by decide)).trans old.2.1,?_⟩
  intro a b eq
  have vals := old.2.2 a b eq
  exact ⟨(fr _ _ (by decide)).trans vals.1,copy vals.2.1,copy vals.2.2⟩

theorem Stream.drop_front {h : Storage} (pre post : List SiteRow) (old : Stream h (pre++post)) : Stream h post := by
  induction pre with | nil => exact old | cons z zs ih => exact ih old.2

theorem Segment.append_stream {h : Storage} {xs ys : List SiteRow} (st : Segment h (rowHead ys) xs) (end_ : Stream h ys) :
    Stream h (xs++ys) := by
  induction xs with
  | nil => exact end_
  | cons v vs ih =>
    exact ⟨(show headTo (rowHead ys) vs=rowHead (vs++ys) by cases vs <;> rfl) ▸ st.1,ih st.2.2⟩

theorem Stream.relinked {h : Storage} (i : ℕ) (w : Word) (xs : List SiteRow) (off : i∉xs.map SiteRow.addr) (st : Stream h xs) :
    Stream (setField h i 1 w) xs := by
  induction xs with
  | nil => trivial
  | cons z zs ih =>
    have sep : i≠z.addr ∧ i∉zs.map SiteRow.addr := by simpa only [List.map_cons,List.mem_cons,not_or] using off
    exact ⟨SiteRow.relinked st.1 (fun a f ne => read_set_other _ _ _ _ _ _ (.inr ne)) ((read_set_other _ _ _ _ _ _ (.inl sep.1.symm)).trans st.1.1),ih sep.2 st.2⟩

theorem relink_thread (h : Storage) (head : ℕ) (pre old new_ post : List SiteRow)
    (start : read h head 1=some (rowHead (pre++old++post))) (prior : Stream h (pre++old++post))
    (changed : Segment h (rowHead post) new_) (nd : (head::(pre++new_++post).map SiteRow.addr).Nodup) :
    let k := setField h (predecessor head pre) 1 (headTo (rowHead post) new_)
    read k head 1=some (rowHead (pre++new_++post)) ∧ Stream k (pre++new_++post) := by
  induction pre generalizing head with
  | nil =>
    have live := Retained.read_live start
    have join_ : headTo (rowHead post) new_=rowHead (new_++post) := by cases new_ <;> rfl
    exact ⟨by simp [predecessor,set_read live,join_],
      (changed.append_stream (Stream.drop_front old post prior)).relinked head _ _ (List.nodup_cons.mp nd).1⟩
  | cons v vs ih =>
    have small := (List.nodup_cons.mp nd).2
    obtain ⟨first,tail⟩ := ih v.addr prior.1.1 prior.2 small
    have sep : head≠predecessor v.addr vs := by
      intro eq
      have m := predecessor_mem v.addr vs
      rcases List.mem_cons.mp m with hit|in_
      · exact (List.nodup_cons.mp nd).1 ((eq.trans hit) ▸ List.mem_cons_self)
      · exact (List.nodup_cons.mp nd).1 (eq ▸ .tail _ (show predecessor v.addr vs∈(vs++new_++post).map SiteRow.addr by simp [in_]))
    exact ⟨(read_set_other _ _ _ _ _ _ (.inl sep)).trans start,SiteRow.relinked prior.1 (fun a f ne => read_set_other _ _ _ _ _ _ (.inr ne)) first,tail⟩

theorem relink_run (s : Mem) (head : ℕ) (pre old new_ post : List SiteRow)
    (start : read s.heap head 1=some (rowHead (pre++old++post))) (prior : Stream s.heap (pre++old++post))
    (changed : Segment s.heap (rowHead post) new_) (nd : (head::(pre++new_++post).map SiteRow.addr).Nodup)
    (before : s.reg 68=.ptr (predecessor head pre)) (replacement : s.reg 62=headTo (rowHead post) new_) :
    ∃ t,((putField 68 1 62 : Code).code 5).Runs s t 1 s.size ∧
      read t.heap head 1=some (rowHead (pre++new_++post)) ∧ Stream t.heap (pre++new_++post) ∧ t.reg=s.reg ∧
      (∀a f,a≠predecessor head pre ∨ f≠1 → read t.heap a f=read s.heap a f) ∧ t.heap.keys=s.heap.keys := by
  have live : predecessor head pre∈s.heap.keys := by
    induction pre generalizing head with
    | nil => exact Retained.read_live start
    | cons v vs ih => exact ih v.addr prior.1.1 prior.2 (List.nodup_cons.mp nd).2 before
  let t : Mem := {s with heap:=setField s.heap (predecessor head pre) 1 (headTo (rowHead post) new_)}
  have wr := putField_exec (s:=s) (b:=68) (f:=1) (v:=62) before live
  rw [replacement] at wr
  have next := relink_thread s.heap head pre old new_ post start prior changed nd
  exact ⟨t,((putField 68 1 62 : Code).sound 5 wr).1,next.1,next.2,rfl,fun _ _ ne => read_set_other _ _ _ _ _ _ ne,set_keys ..⟩

end DCH.Merger.Physical.PaperReplace.EqualityIndex
