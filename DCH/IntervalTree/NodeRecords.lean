module

public import DCH.IntervalTree.HomeKeys
import Mathlib.Tactic

/-! A level and the least leaf key identify a unique B-tree node.
This is the mathematical address used in the snapshot layout. Each
record also certifies its capacity at that height. -/

@[expose] public section
noncomputable section
namespace DCH.IntervalTree.BTree

theorem record_bounds {g h} (hg : 2 ≤ g) (t : Tree ℝ g h) (e : NodeName × List ℝ) (mem : e ∈ records t) :
    e.1.1 ≤ h ∧ e.1.2 ∈ leaves t ∧ e.2.length ≤ (2*g)^e.1.1 := by
  induction h with
  | zero =>
    obtain rfl : e = ((0,t),[t]) := List.mem_singleton.mp mem
    exact ⟨le_rfl,List.mem_cons_self,le_rfl⟩
  | succ h ih =>
    rcases List.mem_cons.mp mem with rfl|hm
    · exact ⟨le_rfl,(ends_mem hg t).1,subtree_capacity t⟩
    · obtain ⟨c,hc,he⟩ := List.mem_flatMap.mp hm
      have sub := ih c he
      exact ⟨sub.1.trans (Nat.le_succ _),List.mem_flatMap.mpr ⟨c,hc,sub.2.1⟩,sub.2.2⟩

private theorem distinct_records {g h} (hg : 2 ≤ g) (cs : List (Tree ℝ g h))
    (sorted : (cs.flatMap leaves).Pairwise (· < ·))
    (children : ∀ t ∈ cs, (records t).Pairwise (fun a b => a.1 ≠ b.1)) :
    (cs.flatMap records).Pairwise (fun a b => a.1 ≠ b.1) := by
  rw [List.pairwise_flatMap]
  refine ⟨children,(List.pairwise_flatMap.mp sorted).2.imp ?_⟩
  intro a b left i hi j hj eq
  have across := left i.1.2 (record_bounds hg a i hi).2.1 j.1.2 (record_bounds hg b j hj).2.1
  exact across.ne (congrArg Prod.snd eq)

theorem records_unique {g h} (hg : 2 ≤ g) (t : Tree ℝ g h) (sorted : (leaves t).Pairwise (· < ·)) :
    (records t).Pairwise (fun a b => a.1 ≠ b.1) := by
  induction h with
  | zero => simp [records]
  | succ h ih =>
    apply List.pairwise_cons.mpr ⟨?_,distinct_records hg t.val sorted
      (fun c hc => ih _ ((List.pairwise_flatMap.mp sorted).1 c hc))⟩
    intro rec hr eq
    obtain ⟨c,hc,he⟩ := List.mem_flatMap.mp hr
    have below := (record_bounds hg c rec he).1
    have same := congrArg Prod.fst eq
    change h+1 = rec.1.1 at same
    omega

theorem Root.records_unique {g} (hg : 2 ≤ g) (t : Root ℝ g) (sorted : t.keys.Pairwise (· < ·)) :
    t.records.Pairwise (fun a b => a.1 ≠ b.1) := by
  cases t with
  | empty | one => simp [Root.records]
  | node cs deg =>
    rename_i h
    apply List.pairwise_cons.mpr ⟨?_,distinct_records hg cs sorted
      (fun c hc => BTree.records_unique hg _ ((List.pairwise_flatMap.mp sorted).1 c hc))⟩
    intro rec hr eq
    obtain ⟨c,hc,he⟩ := List.mem_flatMap.mp hr
    have below := (record_bounds hg c rec he).1
    have same := congrArg Prod.fst eq
    change h+1 = rec.1.1 at same
    omega

theorem Root.key_list_unique {g} (hg : 2 ≤ g) (t : Root ℝ g) (sorted : t.keys.Pairwise (· < ·))
    (u : NodeName) (a b : List ℝ) (ha : (u,a) ∈ t.records) (hb : (u,b) ∈ t.records) : a = b := by
  have localUnique (rs : List (NodeName × List ℝ)) (ok : rs.Pairwise (fun x y => x.1 ≠ y.1))
      (ma : (u,a) ∈ rs) (mb : (u,b) ∈ rs) : a = b := by
    induction rs with
    | nil => contradiction
    | cons x rs ih =>
      obtain ⟨sep,tail⟩ := List.pairwise_cons.mp ok
      rcases List.mem_cons.mp ma with rfl|ina
      · rcases List.mem_cons.mp mb with eq|mb
        · exact (congrArg Prod.snd eq).symm
        · exact (sep _ mb rfl).elim
      · rcases List.mem_cons.mp mb with rfl|mb
        · exact (sep _ ina rfl).elim
        · exact ih tail ina mb
  exact localUnique _ (t.records_unique hg sorted) ha hb

theorem Root.home_key {g} (hg : 2 ≤ g) (t : Root ℝ g) (sorted : t.keys.Pairwise (· < ·)) (R : Range)
    (x : ℝ) (within : x ∈ R.points) (member : x ∈ t.keys) (u : NodeName)
    (home : ((t.layout hg).canonical R).ret = some u) :
    ∃ keys, (u,keys) ∈ t.records ∧ x ∈ keys := by
  cases t with
  | empty => contradiction
  | one a =>
    obtain rfl : (0,a) = u := by simpa [Root.layout,subtreeRoute,Route.layout,Layout.canonical] using home
    exact ⟨[a],List.mem_cons_self,member⟩
  | node cs deg =>
    rename_i h
    let addr : NodeName := (h+1,(cs.flatMap leaves).headD 0)
    let ne : cs ≠ [] := List.ne_nil_of_length_pos (by omega)
    let p := buildPage cs ne
    by_cases own : u = addr
    · exact ⟨cs.flatMap leaves,own ▸ List.mem_cons_self,member⟩
    · change ((Layout.slot addr ((p.route (subtreeRoute hg)).layout)).canonical R).ret = some u at home
      have desc : ((p.route (subtreeRoute hg)).layout.canonical R).ret = some u := by
        cases val : ((p.route (subtreeRoute hg)).layout.canonical R).ret with
        | none => simp [Layout.canonical,val,Ne.symm own] at home
        | some v => simpa [Layout.canonical,val] using home
      have ent : p.entries = cs := page_entries _ _
      obtain ⟨c,hc,hx,sel⟩ := p.carry_endpoint hg R x within (by rw [ent]; exact member)
        (by rw [ent]; exact (List.pairwise_flatMap.mp sorted).1) (page_divides hg _ ne sorted) u desc
      rw [ent] at hc
      obtain ⟨ks,rec,contains⟩ := subtree_home_key hg c ((List.pairwise_flatMap.mp sorted).1 c hc) R x within hx u sel
      exact ⟨ks,List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨c,hc,rec⟩),contains⟩

end DCH.IntervalTree.BTree
