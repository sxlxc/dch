module

public import DCH.Merger.Machine.MergeInput
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.MergeMachine
open PointerMachine FingerTree.Code FingerTree.Code.Flow

def Unique (xs : List Cell) := (xs.map Cell.addr).Nodup

private theorem perm_unique {xs ys : List Cell} (p : xs.Perm ys) (h : Unique xs) : Unique ys :=
  (p.map Cell.addr).nodup_iff.mp h

private theorem rotate_left (xs ys acc : List Cell) (p : Cell) :
    (((p::xs)++ys)++acc).Perm ((xs++ys)++p::acc) := List.perm_middle.symm

private theorem rotate_right (xs ys acc : List Cell) (p : Cell) :
    ((xs++p::ys)++acc).Perm ((xs++ys)++p::acc) := by
  exact ((List.perm_middle (l₁:=xs) (l₂:=ys) (a:=p)).append_right acc).trans (rotate_left xs ys acc p)

private theorem take_left {p ps ys acc m t} (fixed_ : Fixed m t) (go : Run 0 4 m t 7)
    (x : Chain m.heap 1 (p::ps)) (y : Chain m.heap 1 ys) (a : Chain m.heap 6 acc)
    (cx : m.regs 0=head (p::ps)) (cy : m.regs 1=head ys) (top : m.regs 2=head acc) (zero : m.regs 3=.nil)
    (uniq : Unique (((p::ps)++ys)++acc)) (merged : merge (p::ps) ys=p::merge ps ys)
    (cont : ∀ n : Memory, Chain n.heap 1 ps → Chain n.heap 1 ys → Chain n.heap 6 (p::acc) →
      n.regs 0=head ps → n.regs 1=head ys → n.regs 2=head (p::acc) → n.regs 3=.nil →
      Unique ((ps++ys)++p::acc) → ∃ z, Outcome ps ys (p::acc) n z) : ∃ z, Outcome (p::ps) ys acc m z := by
  have notin : p.addr ∉ ((ps++ys)++acc).map Cell.addr := (List.nodup_cons.mp uniq).1
  obtain ⟨n,step,outside,frame,pc,other,head_,stay,chain⟩ := take_head_framed false p ps acc t (fixed_.heap ▸ x) (fixed_.heap ▸ a)
    ((fixed_.regs _ (by decide)).trans cx) ((fixed_.regs _ (by decide)).trans top) (by
      intro mem; exact notin (by simp only [List.map_append,List.mem_append]; exact .inr mem))
  have f : Preserves m.heap n.heap 6 := fixed_.heap ▸ frame
  have save {zs : List Cell} (s : Chain m.heap 1 zs) : Chain n.heap 1 zs := f.chain (by decide) (by decide) (by decide) s
  obtain ⟨z,d⟩ := cont n (save x.tail) (save y) chain pc (other.trans ((fixed_.regs _ (by decide)).trans cy))
    head_ (stay.trans ((fixed_.regs _ (by decide)).trans zero)) (perm_unique (rotate_left ..) uniq)
  have before := go.then_ step
  have all_ := before.then_ d.run
  refine ⟨z,⟨?_,f.trans d.frame,by simpa [merged] using d.source,by simpa [merged] using d.start,d.empty,d.null,?kept⟩⟩
  case kept =>
    intro i hi
    simp only [List.map_append,List.map_cons,List.mem_append,List.mem_cons,not_or] at hi
    exact (d.outside i (by simpa using And.intro hi.1.2 hi.2)).trans ((outside i hi.1.1).trans (congrArg (Finmap.lookup i) fixed_.heap))
  simpa [fixed_.heap,←f.1,Nat.mul_add,Nat.add_comm,Nat.add_left_comm,Nat.add_assoc] using all_

private theorem take_right {q qs xs acc m t} (fixed_ : Fixed m t) (go : Run 0 5 m t 7)
    (x : Chain m.heap 1 xs) (y : Chain m.heap 1 (q::qs)) (a : Chain m.heap 6 acc)
    (cx : m.regs 0=head xs) (cy : m.regs 1=head (q::qs)) (top : m.regs 2=head acc) (zero : m.regs 3=.nil)
    (uniq : Unique ((xs++q::qs)++acc)) (merged : merge xs (q::qs)=q::merge xs qs)
    (cont : ∀ n : Memory, Chain n.heap 1 xs → Chain n.heap 1 qs → Chain n.heap 6 (q::acc) →
      n.regs 0=head xs → n.regs 1=head qs → n.regs 2=head (q::acc) → n.regs 3=.nil →
      Unique ((xs++qs)++q::acc) → ∃ z, Outcome xs qs (q::acc) n z) : ∃ z, Outcome xs (q::qs) acc m z := by
  have first : Unique (q::((xs++qs)++acc)) :=
    perm_unique ((List.perm_middle (l₁:=xs) (l₂:=qs) (a:=q)).append_right acc) uniq
  have notin := (List.nodup_cons.mp first).1
  obtain ⟨n,step,outside,frame,pc,other,head_,stay,chain⟩ := take_head_framed true q qs acc t (fixed_.heap ▸ y) (fixed_.heap ▸ a)
    ((fixed_.regs _ (by decide)).trans cy) ((fixed_.regs _ (by decide)).trans top) (by
      intro mem; exact notin (by simp only [List.map_append,List.mem_append]; exact .inr mem))
  have f : Preserves m.heap n.heap 6 := fixed_.heap ▸ frame
  have save {zs : List Cell} (s : Chain m.heap 1 zs) : Chain n.heap 1 zs := f.chain (by decide) (by decide) (by decide) s
  obtain ⟨z,d⟩ := cont n (save x) (save y.tail) chain (other.trans ((fixed_.regs _ (by decide)).trans cx)) pc
    head_ (stay.trans ((fixed_.regs _ (by decide)).trans zero)) (perm_unique (rotate_right ..) uniq)
  have all_ := (go.then_ step).then_ d.run
  refine ⟨z,⟨?_,f.trans d.frame,by simpa [merged] using d.source,by simpa [merged] using d.start,d.empty,d.null,?kept⟩⟩
  case kept =>
    intro i hi
    simp only [List.map_append,List.map_cons,List.mem_append,List.mem_cons,not_or] at hi
    exact (d.outside i (by simpa using And.intro hi.1 hi.2.2)).trans ((outside i hi.2.1).trans (congrArg (Finmap.lookup i) fixed_.heap))
  simpa [fixed_.heap,←f.1,Nat.mul_add,Nat.add_comm,Nat.add_left_comm,Nat.add_assoc] using all_

theorem walk (xs ys acc : List Cell) (m : Memory) (x : Chain m.heap 1 xs) (y : Chain m.heap 1 ys)
    (a : Chain m.heap 6 acc) (cx : m.regs 0=head xs) (cy : m.regs 1=head ys)
    (top : m.regs 2=head acc) (zero : m.regs 3=.nil) (uniq : Unique ((xs++ys)++acc)) :
    ∃ z, Outcome xs ys acc m z := by
  obtain ⟨t,choice,st⟩ := dispatch xs ys m x y cx cy zero
  match xs,ys with
  | [],[] =>
    let n : Memory := ⟨Function.update (Function.update t.regs 0 (head acc)) 2 .nil,t.heap⟩
    have rd := block blocks (b:=6) (dst:=7) (m:=t) (n:=n)
      (by simp [blocks,runOps,Op.apply,st.regs 2 (by decide),top,n]) rfl
    have out := choice.then_ (show Run 6 7 t n 3 by simpa [blocks,Op.allocations] using rd)
    refine ⟨n,⟨by simpa [st.heap] using out,st.heap ▸ Preserves.refl _ _,by simpa [n,st.heap,merge] using a,
      by simp [merge,n,Function.update],by simpa [n,Function.update,head] using (st.regs 1 (by decide)).trans cy,
      by simp [n],fun i _ => congrArg (Finmap.lookup i) st.heap⟩⟩
  | p::ps,[] =>
    apply take_left st choice x y a cx cy top zero uniq (by simp [merge])
    exact walk ps [] (p::acc)
  | [],q::qs =>
    apply take_right st choice x y a cx cy top zero uniq (by simp [merge])
    exact walk [] qs (q::acc)
  | p::ps,q::qs =>
    by_cases lt : q.point.1<p.point.1
    · apply take_right st (by simpa [decision,lt] using choice) x y a cx cy top zero uniq
        (by simp [merge,lt.not_ge])
      exact walk (p::ps) qs (q::acc)
    · apply take_left st (by simpa [decision,lt] using choice) x y a cx cy top zero uniq
        (by simp [merge,le_of_not_gt lt])
      exact walk ps (q::qs) (p::acc)
termination_by xs.length+ys.length
decreasing_by all_goals simp

end DCH.Merger.Physical.MergeMachine
