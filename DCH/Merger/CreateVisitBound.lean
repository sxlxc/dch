module

public import Cslib.Algorithms.Lean.TimeM
public import DCH.Merger.CreateJumpSpec
public import DCH.Merger.ReestablishScan
import Mathlib.Tactic

/-! Each touched extent after the first starts at a distinct clipped vertex in the scanned interval. This pays for the extent scan even if the first shortcut crosses the entire interval. -/
@[expose] public section
noncomputable section
namespace DCH.Merger
open Set Overlay CreateShortcuts ShortcutRuns MarkerGap Cslib.Algorithms.Lean
open scoped Classical
variable {S T : Finset Point} {H : Finset Shortcut} {Z : Set ℝ} {a b c : ℝ}
  {E F : Finset Point} {gs hs : List (MarkerGap S T H)}

namespace CreateShortcuts
open ShortcutGuardScan (Ordered Increasing)
variable {l mid r : List CutGuard} {ms : List Point} {blocks : List Block}

open ApplyShortcuts (facePoint extent_end)

def Scanned (T : Finset Point) (H : Finset Shortcut) (a b : ℝ) (xs : List Point) :=
  ∀p : Point,p.1∈Ioc a b → (p∈xs ↔ p∈ClippedChain T H)

theorem Window.visits (w : Window a b l mid r) (index : Extents T H (l++mid++r))
    (sep : (H : Set Shortcut).PairwiseDisjoint (fun k => k.extent (upperClosure T)))
    {xs : List Point} (read : Scanned T H a b xs) :
    mid.length≤xs.length+1 := by
  cases mid with
  | nil => simp
  | cons h gs =>
    let tag (g : CutGuard) := facePoint g.cut g.lo
    have ord := index.order.sublist (sub ..)
    obtain ⟨first,tail⟩ := List.pairwise_cons.mp ord
    have nodup : (gs.map tag).Nodup := List.pairwise_map.mpr
      (tail.imp (fun {u v} lt (eq : tag u=tag v) => (u.width.trans_lt lt).ne (congrArg Prod.fst eq)))
    have seen : (gs.map tag).toFinset⊆xs.toFinset := by
      intro p m
      obtain ⟨g,gm,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp m)
      have at_ : g∈h::gs := List.mem_cons_of_mem _ gm
      have full := (sub l (h::gs) r).subset at_
      have live := (index.members _).mpr ⟨g,full,rfl⟩
      have valid : (tag g).1∈Ioc a b :=
        ⟨(w.meets h List.mem_cons_self).2.trans_lt (first _ gm),(w.meets g at_).1⟩
      apply List.mem_toFinset.mpr
      apply (read _ valid).mpr
      have dom := (g.cut.extent_survives live sep).trans (index.geometry g full)
      exact extent_end (fun _ mp => (mem_clippedRegion.mp mp).2 _ live) dom g.width (.inl rfl)
    have count := (Finset.card_le_card seen).trans (List.toFinset_card_le xs)
    rw [List.toFinset_card_of_nodup nodup,List.length_map] at count
    exact Nat.succ_le_succ count

theorem cursor_read {x : ℝ} (cur : Reestablish.Cursor (UpperChain (discretize T H)) x)
    (inside : x∈Icc a b) :
    let buf := cur.collect a b
    Sorted buf.middle ∧ Scanned T H a b buf.middle ∧
      buf.middle.length≤openColumns (UpperChain (discretize T H)) a b+2 ∧
      buf.work≤5*buf.middle.length+7 := by
  have ord := upperChain_increasing (discretize T H)
  obtain ⟨ll,rr,eq,_,_,before_,after_,_,length_,cost⟩ := cur.collect_spec inside ord
  rw [eq] at ord
  refine ⟨(List.pairwise_append.mp (List.pairwise_append.mp ord).1).2.1,?_,length_,cost⟩
  intro p pm
  have clip : p∈ClippedChain T H ↔ p∈UpperChain (discretize T H) := by
    simp only [mem_upperChain,ClippedChain,upperVertices,discretize_exact]
  refine Iff.trans ?_ clip.symm
  have subeq := congrArg (fun ys => p∈ys) eq
  change (p∈UpperChain (discretize T H))=(p∈ll++(cur.collect a b).middle++rr) at subeq
  rw [subeq,List.mem_append,List.mem_append]
  exact ⟨fun h => .inl (.inr h),fun h => h.elim
    (fun m => m.resolve_left (fun n => pm.1.not_ge (before_ p n))) (fun n => (after_ _ n).not_ge pm.2 |>.elim)⟩

end CreateShortcuts

end DCH.Merger
