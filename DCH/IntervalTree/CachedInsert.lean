module

public import DCH.IntervalTree.CachedTree
import Mathlib.Tactic

/-! Ordered endpoint insertion through the cached comparison directories.
The same descent handles a repeated endpoint and either neighboring gap. -/

@[expose] public section
noncomputable section
namespace DCH.IntervalTree.BTree.Cached
open scoped Classical

def readKeys {h : ℕ} (cs : List (Child (Tree h))) := cs.flatMap (fun c => keys h c.data)
def Good {h : ℕ} (g : ℕ) (e : Child (Tree h)) := e = entry h e.data ∧ Valid g g h e.data

theorem good_extrema {g h} {e : Child (Tree h)} (ge : Good g e) :
    Extrema (keys h e.data) e.lo e.hi := by
  rw [congrArg Child.lo ge.1,congrArg Child.hi ge.1]
  exact extrema ge.2

theorem readKeys_order {g h : ℕ} {cs : List (Child (Tree h))}
    (good : ∀ c ∈ cs, Good g c) (spans : cs.Pairwise (fun a b => a.hi < b.lo)) :
    (readKeys cs).Pairwise (· < ·) := by
  apply List.pairwise_flatMap.mpr
  refine ⟨fun c hc => key_order (good c hc).2,?_⟩
  apply spans.imp_of_mem
  intro a b ha hb gap x hx y hy
  exact ((good_extrema (good a ha)).bound x hx).2.trans_lt (gap.trans_le ((good_extrema (good b hb)).bound y hy).1)

structure Correct (g min h : ℕ) (x : ℝ) (t : Tree h) (v : Growth (Tree h)) : Prop where
  valid : ∀ a ∈ v.elems, Valid g (if v.extra = 0 then min else g) h a
  ordered : (v.elems.flatMap (keys h)).Pairwise (· < ·)
  membership : ∀ y, y ∈ v.elems.flatMap (keys h) ↔ y = x ∨ y ∈ keys h t

namespace Correct
variable {g min h : ℕ} {x : ℝ} {t : Tree h} {v : Growth (Tree h)}

theorem good (c : Correct g g h x t v) (a) (ha : a ∈ (v.map (entry h)).elems) : Good g a := by
  rw [Growth.elems_map] at ha
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp ha
  exact ⟨by rw [entry_data],by simpa using c.valid b hb⟩

theorem spans (c : Correct g min h x t v) : (v.map (entry h)).elems.Pairwise (fun a b => a.hi < b.lo) := by
  cases v with
  | one a => exact List.pairwise_singleton _ _
  | two a b =>
    have sep := List.pairwise_append.mp (show ((keys h a)++(keys h b)).Pairwise (· < ·) by
      simpa [Growth.elems] using c.ordered)
    have va := c.valid a (by simp [Growth.elems])
    have vb := c.valid b (by simp [Growth.elems])
    have gap := sep.2.2 _ (extrema va).last _ (extrema vb).first
    simpa [Growth.map,Growth.elems] using gap

theorem read_membership (c : Correct g min h x t v) (y : ℝ) :
    y ∈ readKeys (v.map (entry h)).elems ↔ y = x ∨ y ∈ keys h t := by
  simpa [readKeys,List.flatMap_map,Function.comp_def] using c.membership y
end Correct

theorem pageReplacement {g min h : ℕ} {t : Tree (h+1)} (vt : Valid g min (h+1) t) (x : ℝ)
    (us : Growth (Tree h)) (updates : Correct g g h x (t.dir.page.position x).val.data us) :
    let cs := t.replacement x (us.map (entry h))
    (∀ c ∈ cs, Good g c) ∧ cs.Pairwise (fun a b => a.hi < b.lo) ∧
      ∀ y, y ∈ readKeys cs ↔ y = x ∨ y ∈ keys (h+1) t := by
  let pos := t.dir.page.position x
  let news := (us.map (entry h)).elems
  have orig : pos.left ++ pos.val::pos.right = t.entries := t.dir.page.position_eq x
  have base := orig ▸ vt.1.ordered
  have split := List.pairwise_append.mp base
  have childMem : pos.val ∈ t.entries := orig ▸ (List.mem_append_right _ List.mem_cons_self)
  have old := good_extrema (vt.2 _ childMem)
  have nbr := t.dir.page.position_neighbors x (Directory.fields vt.1.fields).1
  have guardL (a) (ha : a ∈ pos.left) (b) (hb : b ∈ news) : a.hi < b.lo := by
    have inf := (good_extrema (updates.good b hb)).first
    have hb' : b.lo ∈ readKeys news := List.mem_flatMap.mpr ⟨b,hb,inf⟩
    rcases (updates.read_membership b.lo).mp hb' with same|inside
    · exact same ▸ nbr.1 a ha
    · exact (split.2.2 a ha _ List.mem_cons_self).trans_le (old.bound _ inside).1
  have guardR (a) (ha : a ∈ news) (b) (hb : b ∈ pos.right) : a.hi < b.lo := by
    have sup := (good_extrema (updates.good a ha)).last
    have ha' : a.hi ∈ readKeys news := List.mem_flatMap.mpr ⟨a,ha,sup⟩
    rcases (updates.read_membership a.hi).mp ha' with same|inside
    · exact same ▸ nbr.2 b hb
    · exact (old.bound _ inside).2.trans_lt ((List.pairwise_cons.mp split.2.1).1 b hb)
  change (∀ c ∈ pos.left ++ news ++ pos.right, _) ∧ (pos.left ++ news ++ pos.right).Pairwise _ ∧ _
  have leftmem (a) (ha : a ∈ pos.left) : a ∈ t.entries := orig ▸ List.mem_append_left _ ha
  have rightmem (a) (ha : a ∈ pos.right) : a ∈ t.entries := orig ▸ List.mem_append_right _ (List.mem_cons_of_mem _ ha)
  refine ⟨?_,?_,?_⟩
  · intro c hc
    rcases List.mem_append.mp hc with lr|r
    · exact (List.mem_append.mp lr).elim (fun l => vt.2 _ (leftmem _ l)) (updates.good c)
    · exact vt.2 _ (rightmem _ r)
  · rw [List.append_assoc,List.pairwise_append]
    refine ⟨split.1,(List.pairwise_append.mpr ⟨updates.spans,(List.pairwise_cons.mp split.2.1).2,guardR⟩),?_⟩
    intro a ha b hb
    exact (List.mem_append.mp hb).elim (guardL _ ha _) (fun hr => split.2.2 _ ha _ (List.mem_cons_of_mem _ hr))
  · intro y
    change y ∈ readKeys (pos.left++news++pos.right) ↔ y = x ∨ y ∈ readKeys t.entries
    rw [←orig]
    have um : y ∈ readKeys news ↔ y = x ∨ y ∈ keys h pos.val.data := updates.read_membership _
    simp only [readKeys,List.flatMap_append,List.flatMap_cons,List.mem_append] at *
    tauto

private theorem leaf_result (g min : ℕ) (x k : ℝ) :
    Correct g min 0 x k (if x = k then Growth.one k else if x < k then .two x k else .two k x) := by
  split
  next eq =>
    subst x
    refine ⟨by intro a ha; trivial,List.pairwise_singleton _ _,?_⟩
    intro y; change y ∈ [k] ↔ y = k ∨ y ∈ [k]; simp
  next ne =>
    split
    next lt =>
      refine ⟨by intro a ha; trivial,?_,?_⟩
      · change [x,k].Pairwise (· < ·); simpa using lt
      · intro y; change y ∈ [x,k] ↔ y = x ∨ y ∈ [k]; simp
    next ge =>
      have lt : k < x := lt_of_le_of_ne (le_of_not_gt ge) (Ne.symm ne)
      refine ⟨by intro a ha; trivial,?_,?_⟩
      · change [k,x].Pairwise (· < ·); simpa using lt
      · intro y; change y ∈ [k,x] ↔ y = x ∨ y ∈ [k]; simp [or_comm]

theorem grow_correct (g : ℕ) (hg : 2 ≤ g) (x : ℝ) (h : ℕ) (min : ℕ) (t : Tree h)
    (valid : Valid g min h t) : Correct g min h x t (grow g x h t).ret := by
  induction h generalizing min with
  | zero =>
    have equal : (grow g x 0 t).ret = (if x = t then .one t else if x < (t : ℝ) then .two x t else .two t x) := by
      rw [grow]; split_ifs <;> rfl
    rw [equal]
    exact leaf_result g min x t
  | succ h ih =>
    let z := (Directory.seek x t.dir []).ret
    let u := (grow g x h z.entry.data).ret
    let es := u.map (entry h)
    let pages := (t.repair g z es).ret
    have sel : z.entry = (t.dir.page.position x).val := (Directory.seek_spec x t.dir []).1.trans
      (t.dir.page.position_lookup x).symm
    have member : z.entry ∈ t.entries := by
      change z.entry ∈ t.dir.page.entries
      rw [←t.dir.page.position_eq x,sel]; exact List.mem_append_right _ List.mem_cons_self
    have sub : Correct g g h x z.entry.data u := ih g _ (valid.2 _ member).2
    obtain ⟨children,order,mem⟩ := pageReplacement valid x u (sel ▸ sub)
    have width (c) (hc : c ∈ t.replacement x es) : c.lo ≤ c.hi := by
      have bounds := good_extrema (children c hc)
      exact (bounds.bound _ bounds.first).2
    obtain ⟨seq,shape,_⟩ := Store.repair_spec hg t valid.1 x es order width
    change pages.elems.flatMap Store.entries = t.replacement x es at seq
    change Correct g min (h+1) x t pages
    have contain (p) (hp : p ∈ pages.elems) (c) (hc : c ∈ (p : Store (Tree h)).entries) : Good g c :=
      children c (seq ▸ List.mem_flatMap.mpr ⟨p,hp,hc⟩)
    have agree : pages.elems.flatMap (keys (h+1)) = readKeys (t.replacement x es) := by
      rw [←seq,readKeys,List.flatMap_assoc]; rfl
    refine ⟨?_,agree ▸ readKeys_order children order,fun y => (agree ▸ mem y)⟩
    intro p hp
    refine ⟨?_,contain p hp⟩
    generalize pageEq : (t.repair g (Directory.seek x t.dir []).ret es).ret = out at shape
    change pages = out at pageEq
    rw [pageEq] at hp ⊢
    cases out with
    | one a =>
      have eq := List.mem_singleton.mp hp
      exact eq ▸ shape
    | two a b =>
      rcases List.mem_cons.mp hp with rfl|tail
      · exact shape.1
      · exact (List.mem_singleton.mp tail) ▸ shape.2

end DCH.IntervalTree.BTree.Cached
