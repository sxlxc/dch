module
public import DCH.Unified.Merger.TwoPhaseEngine.CursorMark
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.TwoPhaseEngine
open PointerMachine HeapFrame DCH.Merger DisjointCore DisjointCoreFront DisjointCoreWindow
open TieBookWrapper (Heap Row Name Split)
open PerturbCmp Overlay Filter PhysMergerStep DisjointCoreTwoPhase ColumnRay Historical CutList
open scoped Classical

namespace Cursor

variable {x : Data} {h : Heap} {b east : Bool} {v q w : Loc}
  {τ : Params} {T : Finset Point} {H : Finset Shortcut}

structure Physical (x : Data) (h : Heap) (b : Bool) : Prop where
  rows : SpineFront.LaneRows h b (x.lane b)
  pins : SpineFront.SurvivingCutPins x h
  owner : ∀ v ∈ x.lane b, ∀ i ∈ v.shortcut, ∃ k ∈ x.cuts b, k.addr = i

structure Model (x : Data) (b : Bool) (τ : Params) (T : Finset Point)
    (H : Finset Shortcut) : Prop where
  chain : ChainAt (x.lane b) τ T
  owned : CurrentOwners τ x b
  sep : (↑(x.family τ b) : Set Shortcut).PairwiseDisjoint (fun c => c.extent (upperClosure T))
  region : clippedRegion (upperClosure T) (x.family τ b) = clippedRegion (upperClosure T) H

theorem Model.vertex (m : Model x b τ T H) (mem : q ∈ x.lane b) : q.eval τ ∈ upperVertices T := by
  rw [←mem_upperChain,←m.chain.order]
  exact List.mem_map_of_mem mem

theorem Model.clear (m : Model x b τ T H) (mem : q ∈ x.lane b) (free : q.shortcut = none) :
    q.eval τ ∈ ClippedChain T H := by
  rw [ClippedChain,←m.region]
  apply SourceFace.real_mem (m.vertex mem)
  intro k mk
  obtain ⟨c,mc,ev⟩ := List.mem_filterMap.mp (List.mem_toFinset.mp mk)
  exact le_of_not_gt fun lt => by
    have eq := (m.owned _ mem _ mc).mpr ⟨_,ev,lt⟩
    rw [free] at eq
    contradiction

theorem Model.skip (m : Model x b τ T H) {c : Cut} (mc : c ∈ x.cuts b)
    (mem : q ∈ x.lane b) (cut : q.shortcut = some c.addr)
    (out : w ∈ x.lane b) (off : w.shortcut ≠ some c.addr)
    (ord : along east (q.eval τ) < along east (w.eval τ)) :
    ∃ z ∈ ClippedChain T H,
      along east (q.eval τ) ≤ along east z ∧ along east z ≤ along east (w.eval τ) := by
  obtain ⟨k,ev,lt⟩ := (m.owned q mem c mc).mp cut
  have hit : k ∈ x.family τ b := List.mem_toFinset.mpr (List.mem_filterMap.mpr ⟨_,mc,ev⟩)
  have free : (w.eval τ).2 ≤ k.height (w.eval τ).1 :=
    le_of_not_gt fun bad => off ((m.owned w out c mc).mpr ⟨_,ev,bad⟩)
  rw [ClippedChain,←m.region]
  exact landmark hit m.sep (m.vertex mem) lt (m.vertex out) free ord

open Direct DCH.Unified.JoinDelete

theorem Physical.links (p : Physical x h b) {pre post : List Loc}
    (split : x.lane b = pre ++ v :: post) :
    ∃ row, h.lookup v.addr = some row ∧ row 1 = first post ∧
      row 3 = last pre ∧ SpineFront.LaneMark (x.lane b) v (row 7) := by
  have len : pre.length < (x.lane b).length := by simp [split]
  have at_ : (x.lane b)[pre.length] = v := by simp [split]
  obtain ⟨_,_,⟨_,lk,_,n,_,a,_,_,o⟩,_⟩ := p.rows.cells _ len
  rw [at_] at lk o
  refine ⟨_,lk,?_,?_,o⟩
  · rw [n,split,List.map_append,DisjointCore.next,first,front,
      List.getElem?_append_right (by simp)]
    simp [List.head?_eq_getElem?]
  rw [a,prev,split,←List.map_take,List.take_left]
  rfl

open DisjointCoreCreate.Bridge (Consecutive)

theorem exposed {lane : List Loc} {a b : Loc} {c : Cut}
    (br : DisjointCore.Bracket lane c a b) :
    ¬SpineFront.Sheltered lane a ∧ ¬SpineFront.Sheltered lane b := by
  obtain ⟨τ,ord,run⟩ := br.run.exists
  obtain ⟨v,mv,own⟩ := br.nonempty
  have ⟨l,r⟩ := (run _ mv).mp own
  constructor
  · rintro ⟨pre,p,q,post,eq,_,_,_,_,same⟩
    have mq : q ∈ lane := by simp [eq]
    rw [eq] at ord mv
    have ⟨_,_,after⟩ := List.pairwise_append.mp ord
    have rest := (List.pairwise_cons.mp (List.pairwise_append.mp ord).2.1).2
    have aq := (List.pairwise_cons.mp rest).1 q List.mem_cons_self
    refine br.neLeft (same.symm.trans ((run _ mq).mpr ⟨aq,?_⟩))
    rcases List.mem_append.mp mv with m|m
    · exact (l.asymm (after _ m _ (by simp))).elim
    rcases List.mem_cons.mp m with e|m
    · subst v
      exact (l.asymm ((List.pairwise_cons.mp (List.pairwise_append.mp ord).2.1).1 _ List.mem_cons_self)).elim
    rcases List.mem_cons.mp m with e|m
    · subst v; exact l.false.elim
    rcases List.mem_cons.mp m with e|m
    · subst v; exact r
    exact ((List.pairwise_cons.mp (List.pairwise_cons.mp rest).2).1 _ m).trans r
  rintro ⟨pre,p,q,post,eq,_,_,_,same,_⟩
  have mp : p ∈ lane := by simp [eq]
  rw [eq] at ord mv
  have ⟨_,rest,after⟩ := List.pairwise_append.mp ord
  have pb := (List.pairwise_cons.mp rest).1 b List.mem_cons_self
  refine br.neRight (same.symm.trans ((run _ mp).mpr ⟨?_,pb⟩))
  rcases List.mem_append.mp mv with m|m
  · exact l.trans (after _ m _ List.mem_cons_self)
  rcases List.mem_cons.mp m with e|m
  · subst v; exact l
  rcases List.mem_cons.mp m with e|m
  · subst v; exact r.false.elim
  exact (r.asymm ((List.pairwise_cons.mp (List.pairwise_cons.mp rest).2).1 _ m)).elim

theorem Physical.readable (p : Physical x h b) (mem : v ∈ x.lane b)
    (clear : ¬SpineFront.Sheltered (x.lane b) v) : ¬scalarTag h v.addr := by
  obtain ⟨_,_,eq⟩ := List.append_of_mem mem
  obtain ⟨_,rd,_,_,mark⟩ := p.links eq
  rintro ⟨_,lk,deep⟩
  obtain rfl := Option.some.inj (lk.symm.trans rd)
  rw [mark.resolve_right (fun m => clear m.2)] at deep
  cases e : v.shortcut <;> simp [e,optPtr] at deep

theorem Model.increasing (m : Model x b τ T H) :
    (x.lane b).Pairwise (fun a c => (a.eval τ).1 < (c.eval τ).1) := by
  have ord := upperChain_increasing T
  rw [←m.chain.order,List.pairwise_map] at ord
  exact ord

theorem Physical.peek (p : Physical x h b) (east : Bool) (mem : v ∈ x.lane b) :
    ∃ row, h.lookup v.addr = some row ∧
      ((row (if east then 1 else 3) = .nil ∧
        ∀ {τ T H}, Model x b τ T H → ∀ z ∈ UpperChain T, along east z ≤ along east (v.eval τ)) ∨
       ∃ q ∈ x.lane b, row (if east then 1 else 3) = .ptr q.addr ∧
        (Consecutive (x.lane b) v q ∨ Consecutive (x.lane b) q v) ∧
        ∀ {τ T H}, Model x b τ T H → along east (v.eval τ) < along east (q.eval τ)) := by
  obtain ⟨pre,post,split⟩ := List.append_of_mem mem
  obtain ⟨row,lk,n,a,_⟩ := p.links split
  refine ⟨_,lk,?_⟩
  cases east
  · induction pre using List.reverseRecOn with
    | nil =>
      refine .inl ⟨a,?_⟩
      intro τ T H m z mz
      rw [←m.chain.order,split] at mz
      obtain ⟨y,my,rfl⟩ := List.mem_map.mp mz
      have ord := m.increasing
      rw [split,List.nil_append] at ord
      rcases List.mem_cons.mp my with rfl|my
      · exact le_rfl
      exact neg_le_neg ((List.pairwise_cons.mp ord).1 _ my).le
    | append_singleton pre q _ =>
      refine .inr ⟨q,by simp [split],?_,.inr ⟨pre,post,by simpa using split⟩,?_⟩
      · change row 3 = _
        simp [a,last,List.getLast?_append,optPtr]
      intro τ T H m
      have ord := m.increasing
      rw [split] at ord
      exact neg_lt_neg ((List.pairwise_append.mp ord).2.2 q (by simp) v List.mem_cons_self)
  cases post with
  | nil =>
    refine .inl ⟨n,?_⟩
    intro τ T H m z mz
    rw [←m.chain.order,split] at mz
    obtain ⟨y,my,rfl⟩ := List.mem_map.mp mz
    have ord := m.increasing
    rw [split] at ord
    rcases List.mem_append.mp my with my|my
    · exact ((List.pairwise_append.mp ord).2.2 _ my _ List.mem_cons_self).le
    obtain rfl := List.mem_singleton.mp my
    exact le_rfl
  | cons q post =>
    refine .inr ⟨q,by simp [split],n,.inl ⟨pre,post,split⟩,?_⟩
    intro τ T H m
    have ord := m.increasing
    rw [split] at ord
    exact (List.pairwise_cons.mp (List.pairwise_append.mp ord).2.1).1 q List.mem_cons_self

end Cursor

end DCH.Unified.Merger.TwoPhaseEngine
