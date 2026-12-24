module

public import DCH.IntervalTree.AddressHome
import Mathlib.Tactic

/-! The owner returned by the addressed search is the lowest common
ancestor of the two stored endpoint leaves. This characterization makes
no reference to the binary shape selected for a page on rebuild. -/

@[expose] public section
noncomputable section
namespace DCH.IntervalTree.BTree
open Cslib.Algorithms.Lean Set

theorem Directory.map_divides {α β} (f : α → β) (d : Directory α) :
    (d.map f).page.Divides Child.lo Child.hi ↔ d.page.Divides Child.lo Child.hi := by
  induction d with
  | tip => rfl
  | fork _ _ k l r il ir => simp [Directory.map,Directory.page,Page.Divides,il,ir,Child.map]

theorem Directory.common {α} (p : Directory α) (split : p.page.Divides Child.lo Child.hi) (a b : ℝ) (ord : a ≤ b)
    (c : Child α) (hc : c ∈ p.page.entries) (left : c.lo ≤ a) (right : b ≤ c.hi) :
    (p.shared a b).ret = some c := by
  induction p with
  | tip e => rw [List.mem_singleton.mp hc]; rfl
  | fork _ _ k l r il ir =>
    rcases List.mem_append.mp hc with m|m
    · have guard := right.trans_lt (split.1 c m)
      simpa [shared,guard] using il split.2.2.1 m
    · have guard := (split.2.1 c m).trans_le left
      by_cases drop : b<k
      · have low := split.2.1 c m
        exact False.elim (by linarith)
      · simpa [shared,guard,drop] using ir split.2.2.2 m

namespace Addressed

theorem key_extrema {g min h} (t : Tree h) (vt : Valid g min h t) : Cached.Extrema (keys h t) (entry h t).lo (entry h t).hi := by
  have e := Cached.extrema vt
  rwa [←congrArg Child.lo (forget_entry h t),←congrArg Child.hi (forget_entry h t)] at e

theorem child_fields {g min h} (t : Tree (h+1)) (vt : Valid g min (h+1) t) (c : Child (Tree h)) (hc : c ∈ t.2.entries) :
    Cached.Extrema (keys h c.data) c.lo c.hi := by
  have m : c.map (forget h) ∈ (forget (h+1) t).entries := by change _ ∈ (t.2.map _).entries; rw [Store.map_entries]; exact List.mem_map_of_mem hc
  exact Cached.good_extrema (vt.2 _ m)

theorem shared_of_keys {g min h} (t : Tree (h+1)) (v : Valid g min (h+1) t) (a b : ℝ) (ord : a≤b)
    (c : Child (Tree h)) (hc : c ∈ t.2.entries) (ha : a ∈ keys h c.data) (hb : b ∈ keys h c.data) :
    (t.2.dir.shared a b).ret = some c := by
  have split := (Directory.map_divides (forget h) t.2.dir).mp (Directory.fields v.1.fields).1
  have ext := child_fields t v c hc
  exact t.2.dir.common split a b ord c hc (ext.bound a ha).1 (ext.bound b hb).2

theorem selected_keys {g min h} (t : Tree (h+1)) (v : Valid g min (h+1) t) (a b : ℝ) (ord : a≤b)
    (c : Child (Tree h)) (select : (t.2.dir.shared a b).ret = some c) (ha : a ∈ keys (h+1) t) (hb : b ∈ keys (h+1) t) :
    a ∈ keys h c.data ∧ b ∈ keys h c.data := by
  let p := (forget (h+1) t).dir
  have same := Directory.map_shared (forget h) a b t.2.dir
  have hit : (p.shared a b).ret = some (c.map (forget h)) := by change ((t.2.dir.map (forget h)).shared a b).ret = _; simp [same,select]
  have ⟨l,r⟩ := Directory.shared_lookup p ord hit
  have left := Cached.lookup_member a p.page (Directory.fields v.1.fields).1 g v.2 ha
  have right := Cached.lookup_member b p.page (Directory.fields v.1.fields).1 g v.2 hb
  rw [l] at left; rw [r] at right; exact ⟨left,right⟩

def Both (a b : ℝ) (h : ℕ) (t : Tree h) := a ∈ keys h t ∧ b ∈ keys h t

inductive Owner (a b : ℝ) : (h : ℕ) → Tree h → ℕ → Prop
  | leaf (t : Tree 0) (points : Both a b 0 t) : Owner a b 0 t t.1
  | localNode {h} (t : Tree (h+1)) (points : Both a b (h+1) t)
      (separate : ∀ c ∈ t.2.entries, ¬Both a b h c.data) : Owner a b (h+1) t t.1
  | child {h} (t : Tree (h+1)) (c : Child (Tree h)) (member : c ∈ t.2.entries) {u} (below : Owner a b h c.data u) : Owner a b (h+1) t u

theorem Owner.both {a b h t u} (placed : Owner a b h t u) : Both a b h t := by
  induction placed with
  | leaf _ p | localNode _ p _ => exact p
  | child t c member _ ih =>
    unfold Both; rw [keys_succ]
    exact ⟨List.mem_flatMap.mpr ⟨c,member,ih.1⟩,List.mem_flatMap.mpr ⟨c,member,ih.2⟩⟩

theorem Owner.address {a b h t u} (placed : Owner a b h t u) : u ∈ labels h t := by
  induction placed with
  | leaf => exact List.mem_cons_self
  | localNode => exact List.mem_cons_self
  | child t c member _ ih => exact List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨c,member,ih⟩)

theorem Owner.locate {a b h t u g min} (placed : Owner a b h t u) (v : Valid g min h t) (ord : a≤b) :
    (Addressed.locate a b h t).ret.addr = u := by
  induction placed generalizing min with
  | leaf => rfl
  | localNode t points separate =>
    have no : (t.2.dir.shared a b).ret = none := by
      cases sel : (t.2.dir.shared a b).ret with
      | none => rfl
      | some c => exact (separate _ (shared_mem _ _ _ sel) (selected_keys t v a b ord c sel points.1 points.2)).elim
    simp [Addressed.locate,no,self,id]
  | child t c hc sub ih =>
    have select := shared_of_keys t v a b ord c hc sub.both.1 sub.both.2
    simpa [Addressed.locate,select] using ih (child_valid t v _ hc)

theorem locate_owner {a b g min h} (ord : a≤b) (t : Tree h) (v : Valid g min h t) (inside : Both a b h t) :
    Owner a b h t (locate a b h t).ret.addr := by
  induction h generalizing min with
  | zero => exact .leaf t inside
  | succ h ih =>
    cases sel : (t.2.dir.shared a b).ret with
    | none =>
      simp only [locate,sel]; apply Owner.localNode _ inside
      intro c hc kids; have some := shared_of_keys t v a b ord c hc kids.1 kids.2
      rw [sel] at some; contradiction
    | some c =>
      have hc := shared_mem _ _ _ sel
      simp only [locate,sel]
      exact .child _ c hc (ih c.data (child_valid t v c hc) (selected_keys t v a b ord c sel inside.1 inside.2))

end Addressed
end DCH.IntervalTree.BTree
