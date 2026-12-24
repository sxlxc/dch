module

public import DCH.IntervalTree.SiblingLoad
import Mathlib.Tactic

/-! The original subtree whose overflow is about to be handled contains
both endpoints of every possible arriving handle from the lower cascade.
This relates intermediate occupancy to the original low-node key bound. -/

@[expose] public section
noncomputable section
namespace DCH.IntervalTree.BTree.Addressed
open Set

theorem Owner.atChild {h a b t u} (own : Owner a b (h+1) t u) (unique : (labels (h+1) t).Nodup)
    (c : Child (Tree h)) (hc : c ∈ t.2.entries) (inside : u ∈ labels h c.data) :
    Owner a b h c.data u := by
  cases own with
  | localNode =>
    exact ((List.nodup_cons.mp unique).1 (List.mem_flatMap.mpr ⟨c,hc,inside⟩)).elim
  | child t d member sub =>
    by_cases eq : d=c
    · exact eq ▸ sub
    · exact (distinct_siblings _ t.2.entries (List.nodup_cons.mp unique).2 member hc eq sub.address inside).elim

def Cloud (e : Event) (tail : List Event) (u : ℕ) := u=e.old ∨ u ∈ tail.map Event.old

structure Located {h} (t : Tree h) (e : Event) (tail : List Event) : Prop where
  population : ∃ z ks, (z,ks) ∈ subtrees h t ∧ z.addr=e.old ∧ z.height=e.height ∧
    ∀ a b u, Owner a b h t u → Cloud e tail u → a ∈ ks ∧ b ∈ ks
  root : Cloud e tail (id h t) → e.old=id h t

theorem grow_located {g n h} (t : Tree h) (v : Valid g n h t) (p f : ℕ) (uniq : IsFresh f h t) (x : ℝ) :
    ∀ before e after_, (grow g x p f h t).ret.events=before++e::after_ → Located t e after_ := by
  induction h generalizing n p f with
  | zero =>
    intro before e after_ seq
    have no : (grow g x p f 0 t).ret.events=[] := by by_cases eq : x=t.2 <;> by_cases lt : x<t.2 <;> simp [grow,eq,lt]
    rw [no] at seq; simp at seq
  | succ h ih =>
    let c := (Directory.seek x t.2.dir []).ret.entry
    let z := (grow g x t.1 f h c.data).ret
    let up := (t.2.repair g (Directory.seek x t.2.dir []).ret (z.result.map (entry h))).ret
    have hc : c ∈ t.2.entries := focused h t x
    have nested (pre e after_) (seq : z.events=pre++e::after_) : Located t e after_ := by
      have localInfo := ih c.data (child_valid t v c hc) t.1 f (child_fresh t uniq c hc) pre e after_ seq
      have subset (u) (hu : Cloud e after_ u) : u ∈ labels h c.data := by
        apply event_scope g x t.1 f h c.data
        change u ∈ z.events.map Event.old; rw [seq,List.map_append,List.map_cons]
        exact List.mem_append_right _ (List.mem_cons.mpr hu)
      obtain ⟨node,ks,rec,addr,height,allKeys⟩ := localInfo.population
      refine ⟨⟨node,ks,List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨c,hc,rec⟩),addr,height,?_⟩,?_⟩
      · intro a b u own inside; exact allKeys a b u (own.atChild uniq.1 c hc (subset _ inside)) inside
      · intro top; exact ((List.nodup_cons.mp uniq.1).1 (List.mem_flatMap.mpr ⟨c,hc,subset _ top⟩)).elim
    intro pre e after_ seq; change (attach t.1 p z up).events=_ at seq
    cases step : up with
    | one => rw [step] at seq; exact nested pre e after_ seq
    | two l r =>
      rw [step] at seq
      cases pre with
      | nil =>
        obtain ⟨eq,tail⟩ := List.cons.inj seq
        subst e; subst after_
        exact ⟨⟨self (h+1) t,keys (h+1) t,List.mem_cons_self,rfl,rfl,fun _ _ _ own _ => own.both⟩,fun _ => rfl⟩
      | cons a pre => exact nested pre e after_ (List.cons.inj seq).2

theorem add_located {g} (s : State) (v : s.Valid g) (x : ℝ) (pre : List Event) (e : Event) (tail : List Event)
    (seq : (add g x s).ret.2=pre++e::tail) :
    ∃ ks : Finset ℝ, ks.card≤(2*g)^e.height ∧
      (∀ a b u, s.root.Owns a b u → Cloud e tail u → a ∈ ks ∧ b ∈ ks) ∧
      (∀ u, Maintenance.RootAddr s.root=some u → Cloud e tail u → e.old=u) := by
  cases s with | mk root n =>
    cases root with
    | empty => simp [add] at seq
    | live h t =>
      have localInfo := grow_located t v.1 n (n+1) ⟨v.2.1,fun i hi => (v.2.2 i hi).trans (Nat.lt_succ_self _)⟩ x pre e tail seq
      obtain ⟨z,ks,rec,_,height,cap⟩ := localInfo.population
      refine ⟨ks.toFinset,(List.toFinset_card_le _).trans ((record_capacity t v.1 rec).trans_eq (congrArg ((2*g)^·) height)),?_,?_⟩
      · intro a b u own cloud; have k := cap a b u own cloud
        exact ⟨List.mem_toFinset.mpr k.1,List.mem_toFinset.mpr k.2⟩
      · intro u same cloud; obtain rfl := Option.some.inj same; exact localInfo.root cloud

end DCH.IntervalTree.BTree.Addressed
