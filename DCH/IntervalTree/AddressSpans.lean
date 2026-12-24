module

public import DCH.IntervalTree.AddressIdentity
public import DCH.IntervalTree.CachedHome
import Mathlib.Tactic

/-! Every surviving node of the interval tree that was not split keeps
its address and a geometric span containing its old span. Thus endpoint
insertions alone cannot invalidate any physical line placed at such a
node, including a certificate for a currently hidden line. -/

@[expose] public section
noncomputable section
namespace DCH.IntervalTree.BTree.Addressed
open Set Cslib.Algorithms.Lean

structure Site where
  addr : ℕ
  height : ℕ
  lo : ℝ
  hi : ℝ

def Site.span (u : Site) := Icc u.lo u.hi

def self (h : ℕ) (t : Tree h) : Site := ⟨id h t,h,(entry h t).lo,(entry h t).hi⟩

def subSites {h : ℕ} (sites : Tree h → List Site) (cs : List (Child (Tree h))) := cs.flatMap (fun c => sites c.data)

def sites : (h : ℕ) → Tree h → List Site
  | 0,t => [self 0 t]
  | h+1,t => self (h+1) t :: subSites (sites h) t.2.entries

def allSites (h : ℕ) (v : Growth (Tree h)) := v.elems.flatMap (sites h)

theorem sites_labels (h : ℕ) (t : Tree h) : (sites h t).map Site.addr = labels h t := by
  induction h with
  | zero => rfl
  | succ h ih => simp [sites,subSites,labels,self,id,List.map_flatMap,ih]

theorem self_present (h : ℕ) (t : Tree h) : self h t ∈ sites h t := by cases h <;> exact List.mem_cons_self

theorem entry_data (h : ℕ) (t : Tree h) : (entry h t).data = t := by cases h <;> rfl

theorem get_correct {g n h} (hg : 2≤g) (t : Tree h) (wf : Valid g n h t) (parent fresh : ℕ) (x : ℝ) :
    Cached.Correct g n h x (forget h t) ((grow g x parent fresh h t).ret.result.map (forget h)) := by
  rw [(grow_sim g x parent fresh h t).1,(Cached.logged_sim g x h _).1]
  exact Cached.grow_correct g hg x h n (forget h t) wf

theorem span_grows {g n h} (hg : 2≤g) (t : Tree h) (wf : Valid g n h t) (parent fresh : ℕ) (x : ℝ)
    (u : Tree h) (one : (grow g x parent fresh h t).ret.result = .one u) : (self h t).span ⊆ (self h u).span := by
  have c := get_correct hg t wf parent fresh x
  rw [one] at c
  have vu := c.valid (forget h u) (List.mem_singleton_self _)
  have contain (a : ℝ) (ha : a ∈ Cached.keys h (forget h t)) : a ∈ Cached.keys h (forget h u) := by
    simpa only [Growth.map,Growth.elems,List.flatMap_cons,List.flatMap_nil,List.append_nil] using
      (c.membership a).mpr (Or.inr ha)
  have before := Cached.extrema wf
  have after := Cached.extrema vu
  have low := (after.bound _ (contain _ before.first)).1
  have high := (after.bound _ (contain _ before.last)).2
  have lows (a : Tree h) : (Cached.entry h (forget h a)).lo = (entry h a).lo := (congrArg Child.lo (forget_entry h a)).symm
  have highs (a : Tree h) : (Cached.entry h (forget h a)).hi = (entry h a).hi := (congrArg Child.hi (forget_entry h a)).symm
  simp only [lows,highs] at low high
  exact Icc_subset_Icc low high

theorem sites_below {h} (ps : Growth (Store (Tree h))) (old parent : ℕ) (z : Batch h)
    (c : Child (Tree h)) (hc : c ∈ ps.elems.flatMap Store.entries)
    (u : Site) (seen : u ∈ sites h c.data) :
    u ∈ allSites (h+1) (attach old parent z ps).result := by
  cases ps with
  | one a =>
    simp only [Growth.elems,List.flatMap_cons,List.flatMap_nil,List.append_nil] at hc
    exact List.mem_flatMap.mpr ⟨_,List.mem_cons_self,List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨c,hc,seen⟩)⟩
  | two a b =>
    simp only [Growth.elems,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.mem_append] at hc
    rcases hc with l|r
    · exact List.mem_flatMap.mpr ⟨_,List.mem_cons_self,List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨c,l,seen⟩)⟩
    · exact List.mem_flatMap.mpr ⟨_,List.mem_cons_of_mem _ List.mem_cons_self,List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨c,r,seen⟩)⟩

theorem unchanged_span {g n h} (hg : 2≤g) (t : Tree h) (wf : Valid g n h t)
    (parent fresh : ℕ) (x : ℝ) (u : Site) (occurs : u ∈ sites h t)
    (survives : u.addr ∉ (grow g x parent fresh h t).ret.events.map Event.old) :
    ∃ v ∈ allSites h (grow g x parent fresh h t).ret.result,
      v.addr = u.addr ∧ v.height = u.height ∧ u.span ⊆ v.span := by
  induction h generalizing n parent fresh with
  | zero =>
    obtain rfl : u = self 0 t := List.mem_singleton.mp occurs
    refine ⟨self 0 t,?_,rfl,rfl,Subset.rfl⟩
    apply List.mem_flatMap.mpr; refine ⟨t,?_,self_present ..⟩
    by_cases eq : x=t.2 <;> by_cases lt : x<t.2 <;> simp [grow,eq,lt,Growth.elems]
  | succ h ih =>
    let c := (Directory.seek x t.2.dir []).ret
    let z := (grow g x t.1 fresh h c.entry.data).ret
    let up := (t.2.repair g c (z.result.map (entry h))).ret
    let out := attach t.1 parent z up
    change u.addr ∉ out.events.map Event.old at survives
    change ∃ v ∈ allSites (h+1) out.result, _ at ⊢
    rcases List.mem_cons.mp occurs with selfEq|below
    · obtain rfl := selfEq
      cases eq : up with
      | one a =>
        have shape : out.result = .one (t.1,a) := by simp [out,eq,attach]
        refine ⟨self (h+1) (t.1,a),?_,rfl,rfl,span_grows hg t wf parent fresh x _ shape⟩
        rw [shape]; exact List.mem_flatMap.mpr ⟨_,List.mem_cons_self,self_present ..⟩
      | two a b =>
        exact (survives (by simp [out,eq,attach,self,id])).elim
    · obtain ⟨s,member,inner⟩ := List.mem_flatMap.mp below
      have seq := Store.repair_entries hg t.2 (count_fields t wf) x (z.result.map (entry h))
      change up.elems.flatMap Store.entries = _ at seq
      let pos := t.2.dir.page.position x
      have loc : c.entry = pos.val := (Directory.seek_spec x t.2.dir []).1.trans (t.2.dir.page.position_lookup x).symm
      have around := t.2.dir.page.position_eq x
      change pos.left++pos.val::pos.right = t.2.entries at around
      have pre (w : Child (Tree h)) (hw : w ∈ pos.left ∨ w ∈ pos.right) : w ∈ up.elems.flatMap Store.entries := by
        rw [seq]; apply List.mem_append.mpr
        exact hw.imp (List.mem_append_left _) (fun a => a)
      rw [←around] at member
      rcases List.mem_append.mp member with left|sel
      · exact ⟨u,sites_below _ _ _ _ _ (pre s (Or.inl left)) u inner,rfl,rfl,Subset.rfl⟩
      rcases List.mem_cons.mp sel with eq|right
      · have sc : s = c.entry := eq.trans loc.symm
        obtain rfl := sc
        have safe : u.addr ∉ z.events.map Event.old := by
          intro bad; apply survives; cases e : up with
          | one a => simpa [out,e,attach] using bad
          | two a b => simp [out,e,attach,bad]
        obtain ⟨v,hv,addr,level,span⟩ := ih c.entry.data (child_valid t wf _ (focused h t x)) t.1 fresh inner safe
        obtain ⟨q,hq,got⟩ := List.mem_flatMap.mp hv
        have actual : entry h q ∈ up.elems.flatMap Store.entries := by
          rw [seq]; apply List.mem_append_left; apply List.mem_append_right
          rw [Growth.elems_map]; exact List.mem_map_of_mem hq
        exact ⟨v,sites_below _ _ _ _ _ actual v (by rw [entry_data]; exact got),addr,level,span⟩
      · exact ⟨u,sites_below _ _ _ _ _ (pre s (Or.inr right)) u inner,rfl,rfl,Subset.rfl⟩

end DCH.IntervalTree.BTree.Addressed
