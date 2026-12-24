module
public import DCH.Unified.Merger.TieBookWrapper.Frames
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.TieBookWrapper
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DCH.JoinDelete.Physical (Directory)
open FingerTree24Mut (Step)
open scoped Classical

variable {v : Data} {a f : Heap} {xs : List Point} {p : Point} {w : Word} {s : Mem}

theorem Tape.nil (q : Tape v a w []) : w = .nil ∧ a = ∅ := by
  obtain ⟨ids,k,_,path,l⟩ := q.rows
  cases l
  exact ⟨path,by apply Finmap.ext_lookup;intro i; simp [Finmap.lookup_eq_none,← Finmap.mem_keys,k]⟩

theorem Tape.cons (q : Tape v a w (p::xs)) :
    ∃ i r, w = .ptr i ∧ a.lookup i = some r ∧ r 0 = .ptr (v p).base ∧
      r 3 = .ptr (v p).inner ∧ r 4 = bit (v p).side ∧ Tape v (a.erase i) (r 1) xs := by
  obtain ⟨ids,k,nd,path,l⟩ := q.rows
  cases l with
  | @cons _ i _ ids head tl =>
    obtain ⟨r,lk,b,u,y⟩ := head
    obtain ⟨e,z,rd,tail⟩ := path
    obtain rfl := Option.some.inj (rd.symm.trans lk)
    obtain ⟨fr,n⟩ := List.nodup_cons.mp nd
    have ne (j) (m : j ∈ ids) : j ≠ i := fun eq => fr (eq ▸ m)
    refine ⟨i,_,e,rd,b,u,y,ids,?_,n,tail.mono (fun j m => Finmap.lookup_erase_ne (ne j m)),?_⟩
    · rw [Finmap.keys_erase,k,List.toFinset_cons,Finset.erase_insert (by simpa using fr)]
    have move {ys js} (rel : List.Forall₂ (payload v a) ys js) (safe : i ∉ js) :
        List.Forall₂ (payload v (a.erase i)) ys js := by
      induction rel with
      | nil => exact .nil
      | @cons _ j _ _ h _ ih =>
        obtain ⟨t,l0,r0,r3,r4⟩ := h
        simp only [List.mem_cons,not_or] at safe
        obtain ⟨diff,rest⟩ := safe
        exact .cons ⟨_,(Finmap.lookup_erase_ne (Ne.symm diff)).trans l0,r0,r3,r4⟩ (ih rest)
    exact move tl fr

def reverseTape : Code := reverseSpine 1 0 1 2 8

theorem reverse_runs (x : Split s.heap a f) (q : Tape v a (s.reg 0) xs) :
    ∃ t g, reverseTape.Runs s t (9*xs.length+5) s.size ∧ Split t.heap g f ∧
      Tape v g (t.reg 1) xs.reverse ∧ t.reg 0 = .nil ∧ t.reg 8 = .nil ∧
      t.reg 5 = s.reg 5 ∧ t.reg 9 = s.reg 9 := by
  obtain ⟨ids,k,n,sp,l⟩ := q.rows
  obtain ⟨t,g,r,e,d,h,path,pres,c,z,save⟩ :=
    reverseSpine_runs 1 0 1 2 8 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) x.eq x.sep k n sp
  rw [← l.length_eq] at r
  refine ⟨t,g,r,⟨e,d⟩,⟨ids.reverse,by rw [h,k,List.toFinset_reverse],List.nodup_reverse.mpr n,
    path,?_⟩,c,z,save 5 (by decide) (by decide) (by decide) (by decide),
    save 9 (by decide) (by decide) (by decide) (by decide)⟩
  apply List.forall₂_reverse_iff.mpr
  apply l.imp
  rintro q i ⟨v,lk,b,u,y⟩
  obtain ⟨r,rd,eq⟩ := pres _ _ lk
  exact ⟨_,rd,(eq 0 (by decide)).trans b,(eq 3 (by decide)).trans u,(eq 4 (by decide)).trans y⟩

def pop : Micro := .seqList [.read 1 0 2,.read 1 3 3,.read 1 4 4,
  .read 1 1 6,.free 1,.copy 6 1]

structure Loaded (s : Mem) (x : Value) : Prop where
  base : s.reg 2 = .ptr x.base
  inner : s.reg 3 = .ptr x.inner
  side : s.reg 4 = bit x.side

theorem pop_runs (x : Split s.heap a f) (q : Tape v a (s.reg 1) (p::xs)) :
    ∃ t g, (pop.toRoutine 8).Runs s t 11 s.size ∧ Split t.heap g f ∧
      Tape v g (t.reg 1) xs ∧ Loaded t (v p) ∧ s.reg 1 ≠ .nil ∧
      t.reg 0 = s.reg 0 ∧ t.reg 5 = s.reg 5 ∧ t.reg 8 = s.reg 8 ∧ t.reg 9 = s.reg 9 := by
  obtain ⟨i,r,e,l,b,u,y,tail⟩ := q.cons
  let t : Mem := ⟨(((((s.put 2 (r 0)).put 3 (r 3)).put 4 (r 4)).put 6 (r 1)).put 1 (r 1)).reg,
    s.heap.erase i⟩
  have rd := x.read l
  have m : i ∈ s.heap := Finmap.mem_of_lookup_eq_some rd
  have ev : pop.exec s = some t := by
    simp +decide [pop,Step.seqList,Step.exec,e,rd,m,Store.put,t]
  refine ⟨t,_,(Step.sound _ _ ev).1,x.erase (Finmap.mem_of_lookup_eq_some l),
    by simpa +decide [t,Store.put] using tail,⟨?_,?_,?_⟩,by simp [e],?_,?_,?_,?_⟩ <;>
    simp +decide [t,Store.put,b,u,y]

end DCH.Unified.Merger.TieBookWrapper
