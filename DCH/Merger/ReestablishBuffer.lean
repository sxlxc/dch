module

public import DCH.Merger.ReestablishScan
import Mathlib.Tactic

/-! Relate the scanned local buffer to its mathematical window in the
full chain. The program can index the local array from zero, with the
previous and next rows available for interpolation. -/

@[expose] public section
noncomputable section
namespace DCH.Merger.Reestablish
open Set Overlay
open scoped Classical

def Buffer.points (b : Buffer) : List Point := b.previous.toList++b.middle++b.following.toList

def Buffer.store (b : Buffer) (ord : b.points.Pairwise fun p q => p.1<q.1) : ColumnArray b.points :=
  (ColumnArray.build b.points ord).window b.previous.toList.length (b.previous.toList.length+b.middle.length)
    (by omega) (by simp [Buffer.points])

theorem adjacent_repr (P M Q : List Point) :
    ∃ A B : List Point, P++M++Q=A++(P.getLast?.toList++M++Q.head?.toList)++B := by
  obtain ⟨A,e⟩ : ∃ A, P=A++P.getLast?.toList := by
    cases h : P.getLast? with
    | none => simp [List.getLast?_eq_none_iff.mp h]
    | some z =>
      obtain ⟨A,eq⟩ := List.getLast?_eq_some_iff.mp h
      exact ⟨A,eq⟩
  cases Q with
  | nil => exact ⟨A,[],by simpa using congrArg (·++M) e⟩
  | cons q qs => exact ⟨A,qs,by simpa [List.append_assoc] using congrArg (·++(M++q::qs)) e⟩

theorem local_span {P M Q : List Point} {lo hi x : ℝ} (lower : ∀ p∈P, p.1≤lo)
    (upper : ∀ p∈Q, hi<p.1) (sorted : P.Pairwise fun a b => a.1<b.1) (within : x∈Icc lo hi)
    (global : Spans (P++M++Q) x) : Spans (P.getLast?.toList++M++Q.head?.toList) x := by
  obtain ⟨⟨p,hp,le⟩,q,hq,ge⟩ := global
  constructor
  · cases h : P.getLast? with
    | none =>
      have nil_ := List.getLast?_eq_none_iff.mp h
      rw [nil_,List.nil_append] at hp
      obtain m|m := List.mem_append.mp hp
      · exact ⟨p,by simpa using List.mem_append_left Q.head?.toList m,le⟩
      · exact (le.not_gt (within.2.trans_lt (upper p m))).elim
    | some a =>
      obtain ⟨A,eq⟩ := List.getLast?_eq_some_iff.mp h
      exact ⟨a,by simp,(lower a (eq ▸ List.mem_append_right _ List.mem_cons_self)).trans within.1⟩
  · cases h : Q.head? with
    | none =>
      have nil_ := List.head?_eq_none_iff.mp h
      rw [nil_,List.append_nil] at hq
      obtain m|m := List.mem_append.mp hq
      · cases last : P.getLast? with
        | none => simp [List.getLast?_eq_none_iff.mp last] at m
        | some a =>
          obtain ⟨A,split_⟩ := List.getLast?_eq_some_iff.mp last
          rw [split_] at m sorted
          obtain mem|last_ := List.mem_append.mp m
          · have bigger := (List.pairwise_append.mp sorted).2.2 q mem a List.mem_cons_self
            exact ⟨a,by simp,ge.trans bigger.le⟩
          · obtain rfl := List.mem_singleton.mp last_
            exact ⟨q,by simp,ge⟩
      · exact ⟨q,by simp [m],ge⟩
    | some a =>
      obtain ⟨A,eq⟩ := List.head?_eq_some_iff.mp h
      exact ⟨a,by simp,(within.2.trans_lt (upper a (eq ▸ List.mem_cons_self))).le⟩

/-- The local interpolation points and every copied numerical key agree
with a contiguous absolute view of the represented chain. The absolute
view occurs only in this simulation theorem. -/
theorem Cursor.arrays {R : Finset Point} {x lo hi : ℝ} (c : Cursor (UpperChain R) x) (pos : x∈Icc lo hi)
    (ambient : ColumnArray (UpperChain R)) :
    let b := c.collect lo hi
    ∃ (big : ColumnArray (UpperChain R)) (ord : b.points.Pairwise fun p q => p.1<q.1),
      let small := b.store ord
      big.keys.size=b.middle.length ∧ small.keys.size=b.middle.length ∧
      b.work≤5*b.middle.length+7 ∧ b.middle.length≤openColumns (UpperChain R) lo hi+2 ∧
      (∀ z, z∈Icc lo hi → big.Valid z ∧ small.Valid z) ∧
      (∀ z, z∈Icc lo hi → Spans (UpperChain R) z → small.vertical z=big.vertical z) ∧
      (∀ i (h : i<big.keys.size) (g : i<small.keys.size), big.keys.get ⟨i,h⟩=small.keys.get ⟨i,g⟩) := by
  let b := c.collect lo hi
  obtain ⟨P,Q,shape,prev,next,low,high,_,num,work⟩ := c.collect_spec pos (upperChain_increasing R)
  have points : b.points=P.getLast?.toList++b.middle++Q.head?.toList := by simp only [Buffer.points,b,prev,next]
  obtain ⟨A,B,shift⟩ := adjacent_repr P b.middle Q
  have whole : UpperChain R=A++b.points++B := by simpa only [points] using shape.trans shift
  have order := upperChain_increasing R
  rw [whole] at order
  have sort := (List.pairwise_append.mp (List.pairwise_append.mp order).1).2.1
  let smallBase := ColumnArray.build b.points sort
  let large := ambient.window P.length (P.length+b.middle.length) (by omega) (by simp [b,shape])
  let small := smallBase.window P.getLast?.toList.length (P.getLast?.toList.length+b.middle.length)
    (by omega) (by simp [points])
  have sizes : large.keys.size=b.middle.length ∧ small.keys.size=b.middle.length := by
    simp [large,small,ColumnArray.window,SplitArraySpec.size]
  have prevLow (p : Point) (m : p∈P.getLast?.toList) : p.1≤lo := by
    cases h : P.getLast? with
    | none => simp [h] at m
    | some a =>
      obtain ⟨A,eq⟩ := List.getLast?_eq_some_iff.mp h
      have id : p=a := by simpa [h] using m
      exact id ▸ low a (eq ▸ List.mem_append_right _ List.mem_cons_self)
  have nextHigh (p : Point) (m : p∈Q.head?.toList) : hi<p.1 := by
    cases h : Q.head? with
    | none => simp [h] at m
    | some a =>
      obtain ⟨A,eq⟩ := List.head?_eq_some_iff.mp h
      have id : p=a := by simpa [h] using m
      exact id ▸ high a (eq ▸ List.mem_cons_self)
  have valid (z : ℝ) (h : z∈Icc lo hi) : large.Valid z ∧ small.Valid z :=
    ⟨ColumnArray.window_valid _ shape z (fun v m => (low v m).trans h.1) (fun v m => h.2.trans_lt (high v m)),
     ColumnArray.window_valid _ points z (fun v m => (prevLow v m).trans h.1) (fun v m => h.2.trans_lt (nextHigh v m))⟩
  have same : small=b.store sort := by
    unfold small smallBase Buffer.store
    congr 2 <;> simp [b,prev]
  refine ⟨large,sort,sizes.1,same ▸ sizes.2,work,num,fun z h => ⟨(valid z h).1,same ▸ (valid z h).2⟩,?_,?_⟩
  all_goals rw [←same]
  · intro z h span_
    have sortP := upperChain_increasing R
    rw [shape] at sortP
    have local_ : Spans b.points z := points ▸ local_span low high
      (List.pairwise_append.mp (List.pairwise_append.mp sortP).1).1 h (shape ▸ span_)
    have eq := window_height whole local_
    have left := (graph_roof sort _).mp (small.vertical_on sort (valid _ h).2 local_)
    have right := (graph_roof (upperChain_increasing R) _).mp (large.vertical_on (upperChain_increasing R) (valid _ h).1 span_)
    exact Prod.ext (small.vertical_x z |>.trans (large.vertical_x z).symm)
      ((by simpa only [small.vertical_x] using left.2 : (small.vertical z).2=roof b.points z).trans
        (eq.trans (by simpa only [large.vertical_x] using right.2.symm)))
  · intro i h g
    have m : i<b.middle.length := sizes.1 ▸ h
    have key {L first rest suffix : List Point} (s : ColumnArray L) (shape' : L=first++rest++suffix) (inside : i<rest.length) :
        s.keys.data[first.length+i]'(by simp [s.keys_eq,shape']; omega) = rest[i].1 := by
      rw [s.key_eq]
      subst L
      rw [List.getElem_append_left (by simp; omega),List.getElem_append_right (by omega)]
      simp
    exact (key ambient shape m).trans (key smallBase points m).symm

end DCH.Merger.Reestablish
