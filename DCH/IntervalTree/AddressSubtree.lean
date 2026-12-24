module

public import DCH.IntervalTree.AddressCapacity
import Mathlib.Tactic

/-! A low physical node contains both endpoint leaves of each interval
canonically assigned to it. Its finite leaf keys can be charged across
all live blocks, even when older deleted endpoint keys remain present. -/

@[expose] public section
noncomputable section
namespace DCH.IntervalTree.BTree.Addressed
open Set Sentinels
open scoped Classical

def subtrees : (h : ℕ) → Tree h → List (Site × List ℝ)
  | 0,t => [(self 0 t,keys 0 t)]
  | h+1,t => (self (h+1) t,keys (h+1) t)::t.2.entries.flatMap (fun c => subtrees h c.data)

theorem subtrees_sites (h : ℕ) (t : Tree h) : (subtrees h t).map Prod.fst=sites h t := by
  induction h with
  | zero => rfl
  | succ h ih => simp [subtrees,sites,subSites,List.map_flatMap,ih]

theorem key_capacity {g n h} (t : Tree h) (wf : Valid g n h t) : (keys h t).length ≤ (2*g)^h := by
  induction h generalizing n with
  | zero => rfl
  | succ h ih =>
    rw [keys_succ,List.length_flatMap,pow_succ]
    have each := List.sum_le_sum (l := t.2.entries) (f := fun c => (keys h c.data).length) (g := fun _ => (2*g)^h)
      (fun c hc => ih c.data (child_valid t wf c hc))
    simp only [List.map_const',List.sum_replicate_nat] at each
    rw [count_fields t wf] at each
    have cap : t.2.arity ≤ 2*g := wf.1.upper
    exact each.trans ((Nat.mul_le_mul_right ((2*g)^h) cap).trans_eq (Nat.mul_comm ..))

theorem record_capacity {g n h} (t : Tree h) (wf : Valid g n h t) {z ks} (m : (z,ks) ∈ subtrees h t) :
    ks.length ≤ (2*g)^z.height := by
  induction h generalizing n with
  | zero => obtain ⟨rfl,rfl⟩ := Prod.mk.inj (List.mem_singleton.mp m); exact le_rfl
  | succ h ih =>
    rcases List.mem_cons.mp m with eq|other
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq; exact key_capacity t wf
    · obtain ⟨c,hc,inside⟩ := List.mem_flatMap.mp other; exact ih c.data (child_valid t wf c hc) inside

theorem Owner.subtree {a b h t u} (o : Owner a b h t u) :
    ∃ z ks, (z,ks) ∈ subtrees h t ∧ z.addr=u ∧ a ∈ ks ∧ b ∈ ks := by
  induction o with
  | leaf t p | localNode t p _ => exact ⟨_,_,List.mem_cons_self,rfl,p⟩
  | child t c m _ ih =>
    obtain ⟨z,ks,rec,atU,keys⟩ := ih
    exact ⟨z,ks,List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨c,m,rec⟩),atU,keys⟩

theorem node_keys {g} (s : State) (wf : s.Valid g) (z : Site) (seen : z ∈ s.root.sites) :
    ∃ ks : Finset ℝ, ks.card ≤ (2*g)^z.height ∧ ∀ a b, s.root.Owns a b z.addr → a ∈ ks ∧ b ∈ ks := by
  cases s with | mk root n =>
    cases root with
    | empty => contradiction
    | live h t =>
      have inTree : z ∈ sites h t := seen; rw [←subtrees_sites] at inTree
      obtain ⟨⟨site,ks⟩,rec,rfl⟩ := List.mem_map.mp inTree
      let records := subtrees h t
      have ids : (records.map (fun p => p.1.addr)).Nodup := by
        change (List.map (Site.addr ∘ Prod.fst) _).Nodup
        rw [←List.map_map,subtrees_sites,sites_labels]; exact wf.2.1
      refine ⟨ks.toFinset,(List.toFinset_card_le _).trans (record_capacity t wf.1 rec),?_⟩
      intro a b o
      have owned : Owner a b h t site.addr := o
      obtain ⟨v,ls,hr,matchup,left,right⟩ := owned.subtree
      have eq : (v,ls)=(site,ks) := List.inj_on_of_nodup_map ids hr rec matchup
      obtain rfl := (Prod.mk.inj eq).2; exact ⟨List.mem_toFinset.mpr left,List.mem_toFinset.mpr right⟩

theorem nonroot_sentinel {g n h} (t : Tree h) (wf : Valid g n h t) (bounded : ∀ x ∈ keys h t, x ∈ Icc (-1) 1)
    {z : ℕ} (owned : Owner (-1) 1 h t z) (hg : 2≤n) : z=id h t := by
  cases owned with
  | leaf => rfl
  | localNode => rfl
  | @child h t c member u below =>
    have ord := wf.1.ordered
    change (t.2.map (forget h)).entries.Pairwise _ at ord
    rw [Store.map_entries,List.pairwise_map] at ord
    have large : 2 ≤ t.2.entries.length := (count_fields t wf).symm ▸ (hg.trans wf.1.lower)
    obtain ⟨pre,post,seq⟩ := List.append_of_mem member
    rw [seq] at large ord
    have size : pre ≠ [] ∨ post ≠ [] := by by_contra! empty; simp [empty.1,empty.2] at large
    have parent (e : Child (Tree h)) (mem : e ∈ t.2.entries) :
        -1 ≤ e.hi ∧ e.lo ≤ 1 := by
      have ex := child_fields t wf e mem
      rw [keys_succ] at bounded
      exact ⟨(bounded _ (List.mem_flatMap.mpr ⟨e,mem,ex.last⟩)).1,(bounded _ (List.mem_flatMap.mpr ⟨e,mem,ex.first⟩)).2⟩
    have ex := child_fields t wf c member
    have l := (ex.bound _ below.both.1).1
    have r := (ex.bound _ below.both.2).2
    rcases size with left|right
    · obtain ⟨e,mem⟩ := List.exists_mem_of_ne_nil pre left
      have old : e ∈ t.2.entries := seq ▸ List.mem_append_left _ mem
      have lt : e.hi<c.lo := (List.pairwise_append.mp ord).2.2 e mem c List.mem_cons_self
      exact ((parent e old).1.not_gt (lt.trans_le l)).elim
    · obtain ⟨e,mem⟩ := List.exists_mem_of_ne_nil post right
      have old : e ∈ t.2.entries := seq ▸ List.mem_append_right _ (List.mem_cons_of_mem _ mem)
      have lt : c.hi<e.lo := (List.pairwise_cons.mp (List.pairwise_append.mp ord).2.1).1 e mem
      exact ((parent e old).2.not_gt (r.trans_lt lt)).elim

end DCH.IntervalTree.BTree.Addressed
