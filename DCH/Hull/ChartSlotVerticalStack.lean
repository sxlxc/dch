module

public import DCH.Hull.ChartSlotVertical
import Mathlib.Tactic

/-! On descent, a child occurrence receives a return pointer in field four. Only strictly lower occurrences change. The end marker of the vertical thread determines its depth uniquely. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary
open PointerMachine HeapFrame JoinDelete.Physical
open Merger.Physical.SourceSplice (setField set_keys set_read)
open scoped Classical
variable {H K J : Rows 9} {base node i j n : ℕ}

theorem Vertical.origin (v : Vertical H base node i n) : Occurrence H base node i ∧ Ancestor H node := by
  cases v with
  | leaf h t _ | push h t _ _ _ => exact ⟨h,t⟩

theorem Vertical.unique {a b k} (v : Vertical H base node i n) (u : Vertical H a b i k) : n=k := by
  induction v generalizing a b k with
  | leaf _ _ stop =>
    cases u with
    | leaf => rfl
    | push _ _ link _ _ => rw [stop.end_] at link;cases link
  | push _ _ link _ _ ih =>
    cases u with
    | leaf _ _ stop => rw [stop.end_] at link;cases link
    | push _ _ next_ _ rest =>
      have eq := Word.ptr.inj (Option.some.inj (next_.symm.trans link))
      cases eq
      exact congrArg Nat.succ (ih rest)

structure Backlinks (H K : Rows 9) (n : ℕ) : Prop where
  keys : K.keys=H.keys
  same : ∀i f,f≠(4 : Fin 9) → FingerTree.Code.read K i f=FingerTree.Code.read H i f
  off : ∀i,K.lookup i=H.lookup i ∨ ∃b owner k,k<n ∧ Vertical H b owner i k

theorem Backlinks.occ {n} (q : Backlinks H K n) (v : Occurrence H base node i) :
    Occurrence K base node i := by
  obtain ⟨x,hit⟩ := v.baseRow
  obtain ⟨w,rd,link⟩ := v.next
  exact ⟨⟨x,(q.same _ _ (by decide)).trans hit⟩,(q.same _ _ (by decide)).trans v.payload,
    ⟨w,(q.same _ _ (by decide)).trans rd,link⟩,(q.same _ _ (by decide)).trans v.level⟩

theorem Backlinks.top {n} (q : Backlinks H K n) (v : Ancestor H node) :
    Ancestor K node := by
  obtain ⟨a,b,ptr,cell⟩ := v.first
  obtain ⟨size,count⟩ := v.count
  exact ⟨⟨a,b,(q.same _ _ (by decide)).trans ptr,q.occ cell⟩,
    ⟨size,(q.same _ _ (by decide)).trans count⟩⟩

theorem Backlinks.portal (q : Backlinks H K n) (v : Ancestor H node) (link : Portal H node i j) :
    Portal K node i j := by
  have kept : K.lookup node=H.lookup node := by
    rcases q.off node with old|⟨_,_,_,_,path⟩
    · exact old
    · obtain ⟨_,count⟩ := v.count
      have impossible := path.origin.1.level
      rw [count] at impossible;cases impossible
  obtain ⟨loc,dir,b,x,side,tag,owner,back,base_,pos,down⟩ := link
  exact ⟨_,_,_,_,side,(q.same _ _ (by decide)).trans tag,(q.same _ _ (by decide)).trans owner,
    (q.same _ _ (by decide)).trans back,(q.same _ _ (by decide)).trans base_,
    (q.same _ _ (by decide)).trans pos,by rw [FingerTree.Code.read,kept];exact down⟩

theorem Backlinks.path {k} (q : Backlinks H K n) (v : Vertical H base node i k) :
    Vertical K base node i k := by
  induction v with
  | leaf h t last =>
    exact .leaf (q.occ h) (q.top t) ⟨(q.same _ _ (by decide)).trans last.end_,
      (q.same _ _ (by decide)).trans last.next,(q.same _ _ (by decide)).trans last.prev,
      (q.same _ _ (by decide)).trans last.first,(q.same _ _ (by decide)).trans last.last,
      (q.same _ _ (by decide)).trans last.one,(q.same _ _ (by decide)).trans last.empty⟩
  | push h t link loc _ ih =>
    exact .push (q.occ h) (q.top t) ((q.same _ _ (by decide)).trans link) (q.portal t loc) ih

theorem Backlinks.unchanged (q : Backlinks H K n) (v : Vertical H base node i n) :
    K.lookup i=H.lookup i := by
  rcases q.off i with same|⟨_,_,_,lt,other⟩
  · exact same
  · exact (Nat.ne_of_lt lt (other.unique v)).elim

theorem Backlinks.refl (H : Rows 9) : Backlinks H H 0 := ⟨rfl,fun _ _ _ => rfl,fun _ => .inl rfl⟩

theorem Backlinks.return_ (v : Vertical H base node i n) (parent : ℕ) :
    Backlinks H (setField H i 4 (.ptr parent)) (n+1) ∧
    FingerTree.Code.read (setField H i 4 (.ptr parent)) i 4=some (.ptr parent) := by
  obtain ⟨r,rd,ptr⟩ := Option.map_eq_some_iff.mp v.origin.1.payload
  have live := Finmap.mem_of_lookup_eq_some rd
  refine ⟨⟨set_keys ..,?_,?_⟩,by rw [set_read live,ite_eq_left ⟨rfl,rfl⟩]⟩
  · intro j f ne;rw [set_read live,ite_eq_right (fun e => ne e.2)]
  · intro a
    by_cases eq : a=i
    · subst a;exact .inr ⟨base,node,n,by omega,v⟩
    · exact .inl (by rw [setField,rd];exact Finmap.lookup_insert_of_ne _ eq)

theorem Backlinks.compose (q : Backlinks H J (n+1)) (r : Backlinks J K n) :
    Backlinks H K (n+1) := by
  refine ⟨r.keys.trans q.keys,fun i f h => (r.same i f h).trans (q.same i f h),?_⟩
  intro i
  rcases q.off i with h|hit
  · rcases r.off i with same|⟨b,u,k,lt,path⟩
    · exact .inl (same.trans h)
    · have reverse : Backlinks J H (n+1) := by
        refine ⟨q.keys.symm,fun _ _ ne => (q.same _ _ ne).symm,?_⟩
        intro a
        rcases q.off a with same|⟨z,j,m,hp,prior⟩
        · exact .inl same.symm
        · exact .inr ⟨z,j,m,hp,q.path prior⟩
      exact .inr ⟨b,u,k,by omega,reverse.path path⟩
  · exact .inr hit

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary
