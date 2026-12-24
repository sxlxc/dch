module

public import DCH.IntervalTree.DecodedLayout
public import DCH.IntervalTree.CachedHome
import Mathlib.Tactic

/-! Each positive-width chunk installed at a cached node crosses one of
that node's actual separator keys. A permanent sentinel pair also covers
both unbounded cases, so the same proof applies to every possible owner. -/

@[expose] public section
noncomputable section
namespace DCH.IntervalTree.BTree
open Set
open scoped Classical

def Directory.separators {α : Type*} : Directory α → Finset ℝ
  | .tip _ => ∅
  | .fork _ _ k l r => insert k (l.separators ∪ r.separators)

theorem Directory.separator_count {α} (p : Directory α) : p.separators.card < p.page.entries.length := by
  induction p with
  | tip => exact (by decide : 0 < 1)
  | fork _ _ k l r il ir =>
    have a := Finset.card_insert_le k (l.separators ∪ r.separators)
    have b := Finset.card_union_le l.separators r.separators
    simp only [separators,page,Page.entries,List.length_append]; omega

theorem Directory.crossing {α} (p : Directory α) (a b : ℝ) (cross : (p.shared a b).ret = none) :
    ∃ k ∈ p.separators, a ≤ k ∧ k ≤ b := by
  induction p with
  | tip => contradiction
  | fork _ _ k l r il ir =>
    by_cases left : b < k
    · obtain ⟨v,hit,whereAt⟩ := il (by simpa [shared,left] using cross)
      exact ⟨v,by simp [separators,hit],whereAt⟩
    · by_cases right : k < a
      · obtain ⟨v,hit,whereAt⟩ := ir (by simpa [shared,left,right] using cross)
        exact ⟨v,by simp [separators,hit],whereAt⟩
      · exact ⟨k,Finset.mem_insert_self ..,le_of_not_gt right,le_of_not_gt left⟩

theorem Directory.separators_inside {α} (p : Directory α) (wf : p.WellFormed)
    (bounds : ∀ c ∈ p.page.entries, -1 ≤ c.hi ∧ c.lo ≤ 1) (z : ℝ) (hz : z ∈ p.separators) : z ∈ Ioo (-1) 1 := by
  induction p with
  | tip => contradiction
  | fork _ _ k l r il ir =>
    have lhs (c) (hc : c ∈ l.page.entries) := bounds c (List.mem_append_left _ hc)
    have rhs (c) (hc : c ∈ r.page.entries) := bounds c (List.mem_append_right _ hc)
    rcases Finset.mem_insert.mp hz with eq|below
    · obtain rfl := eq
      obtain ⟨left,right,_,_⟩ := wf.1.1
      have low := List.head_mem l.page.entries_nonempty
      have high := List.head_mem r.page.entries_nonempty
      exact ⟨(lhs _ low).1.trans_lt (left _ low),(right _ high).trans_le (rhs _ high).2⟩
    · exact (Finset.mem_union.mp below).elim (il wf.2.1 lhs) (ir wf.2.2 rhs)

namespace Cached

def records : (h : ℕ) → Tree h → List (NodeName × Finset ℝ)
  | 0,t => [((0,t),∅)]
  | h+1,t => ((h+1,t.dir.low),t.dir.separators)::t.entries.flatMap (fun c => records h c.data)

theorem records_names (h : ℕ) (t : Tree h) : (records h t).map Prod.fst = (route h t).layout.names := by
  induction h with
  | zero => rfl
  | succ h ih =>
    simp only [records,route,Route.layout,Layout.names,List.map_cons,List.map_flatMap,page_names]
    congr 1
    apply List.flatMap_congr
    intro b _; exact ih b.data

theorem record_size {g min h} (hg : 2 ≤ g) (t : Tree h) (v : Valid g min h t)
    (bounded : ∀ x ∈ keys h t, x ∈ Icc (-1) 1) (u : NodeName) (ks : Finset ℝ)
    (mem : (u,ks) ∈ records h t) : ks.card < 2*g ∧ ∀ k ∈ ks, k ∈ Ioo (-1) 1 := by
  induction h generalizing min with
  | zero =>
    have zero : ks = ∅ := congrArg Prod.snd (List.mem_singleton.mp mem)
    rw [zero]; simp
    omega
  | succ h ih =>
    rcases List.mem_cons.mp mem with eq|rest
    · have e : ks = t.dir.separators := congrArg Prod.snd eq
      rw [e]
      refine ⟨t.dir.separator_count.trans_le (v.1.count ▸ v.1.upper),?_⟩
      intro k hk
      apply t.dir.separators_inside v.1.fields _ k hk
      intro c hc
      have ext := good_extrema (v.2 c hc)
      exact ⟨(bounded _ (List.mem_flatMap.mpr ⟨c,hc,ext.last⟩)).1,(bounded _ (List.mem_flatMap.mpr ⟨c,hc,ext.first⟩)).2⟩
    · obtain ⟨c,hc,hm⟩ := List.mem_flatMap.mp rest
      exact ih c.data (v.2 _ hc).2 (fun x hx => bounded x (List.mem_flatMap.mpr ⟨c,hc,hx⟩)) hm

theorem owner_cut {g min h} (t : Tree h) (v : Valid g min h t) (a b : ℝ) (ab : a < b)
    (aStored : a ∈ keys h t) (bStored : b ∈ keys h t) :
    ∃ ks, ((locate a b h t).ret.name,ks) ∈ records h t ∧ ∃ k ∈ ks, a ≤ k ∧ k ≤ b := by
  induction h generalizing min with
  | zero =>
    have eq : a = b := (List.mem_singleton.mp aStored).trans (List.mem_singleton.mp bStored).symm
    exact (ab.ne eq).elim
  | succ h ih =>
    cases place : (t.dir.shared a b).ret with
    | none =>
      refine ⟨t.dir.separators,?_,t.dir.crossing _ _ place⟩
      simp [locate,place,self,entry,records]
    | some c =>
      have both := t.dir.shared_lookup ab.le place
      have member : c ∈ t.entries := by
        change c ∈ t.dir.page.entries
        rw [←t.dir.page.position_eq a,←both.1,←t.dir.page.position_lookup]; exact List.mem_append_right _ List.mem_cons_self
      have get (x : ℝ) (old : x ∈ keys (h+1) t) (atC : (t.dir.page.lookup x).ret = c) : x ∈ keys h c.data :=
        atC ▸ lookup_member x t.dir.page (Directory.fields v.1.fields).1 g v.2 old
      obtain ⟨ks,child,hit⟩ := ih c.data (v.2 c member).2 (get a aStored both.1) (get b bStored both.2)
      refine ⟨ks,?_,hit⟩
      simp only [locate,place]
      exact List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨c,member,child⟩)

end Cached
end DCH.IntervalTree.BTree
