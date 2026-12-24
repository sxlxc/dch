module

public import Cslib.Algorithms.Lean.TimeM
public import DCH.Merger.CreateWindowColumns
import Mathlib.Tactic

/-! The interval read from a saved cursor is still exactly the middle of the live extent list after any changes on disjoint open windows. -/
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

variable {K N : Finset Shortcut} {x : ℝ} {old next : List CutGuard} {g : CutGuard}

variable {ll mm rr : List CutGuard}

theorem Window.member (w : Window a b l mid r) (mg : g∈l++mid++r) (inside : x∈Icc a b)
    (hit : x∈Icc g.lo g.hi) : g∈mid := by
  simp only [List.mem_append] at mg
  rcases mg with (left|m)|right
  · exact (w.outside (List.mem_append_left _ left) inside hit).elim
  · exact m
  exact (w.outside (List.mem_append_right _ right) inside hit).elim

theorem Window.cross (w : Window a b l mid r) (ab : a≤b) (mg : g∈mid) :
    ∃x∈Icc a b,x∈Icc g.lo g.hi :=
  ⟨max a g.lo,⟨le_max_left ..,max_le ab (w.meets _ mg).1⟩,le_max_right ..,max_le (w.meets _ mg).2 g.width⟩

theorem Window.include_mid (w : Window a b l mid r) (t : Window a b ll mm rr) (ab : a≤b)
    (idx : Extents T H (l++mid++r)) (other : Extents T K (ll++mm++rr))
    (stable : ∀x∈Icc a b,Agrees T H K x) : mid⊆mm := by
  intro g mg
  obtain ⟨x,ix,hit⟩ := w.cross ab mg
  exact t.member ((stable x ix).extent idx other ((sub ..).subset mg) hit) ix hit

theorem Window.replay (w : Window a b l mid r) (ab : a≤b)
    (idx : Extents T H (l++mid++r)) (other : Extents T K next)
    (stable : ∀x∈Icc a b,Agrees T H K x) :
    ∃ll rr,next=ll++mid++rr ∧ Window a b ll mid rr := by
  obtain ⟨ll,mm,rr,rfl,t⟩ := split (a:=a) (b:=b) other.order
  have mem (g) : g∈mid ↔ g∈mm :=
    ⟨fun h => w.include_mid t ab idx other stable h,
      fun h => t.include_mid w ab other idx (fun x m => (stable x m).symm) h⟩
  have s := idx.order.sublist (sub l mid r)
  have f := other.order.sublist (sub ll mm rr)
  have unique {xs : List CutGuard} (o : Ordered xs) : xs.Nodup :=
    o.imp (fun {u v} lt (eq : u=v) => lt.not_ge (eq ▸ v.width))
  have eq := ((List.perm_ext_iff_of_nodup (unique s) (unique f)).mpr mem).eq_of_pairwise
    (fun u v _ _ lt gt => (lt.not_ge ((v.width.trans gt.le).trans u.width)).elim) s f
  subst mm
  exact ⟨ll,rr,rfl,t⟩

theorem Window.at_column (w : Window a b l mid r) (idx : Extents T H (l++mid++r))
    (t : Window a b ll mid rr) (other : Extents T K (ll++mid++rr))
    (N : Finset Shortcut) (pos : x∈Icc a b) :
    Agrees T (wings l r ∪ N) (wings ll rr ∪ N) x := by
  refine Agrees.of_hits ?_
  intro k hit
  have excl : k∉wings l r := fun h => w.not_wing idx h pos hit
  have excl' : k∉wings ll rr := fun h => t.not_wing other h pos hit
  simp [excl,excl']

end CreateShortcuts

end DCH.Merger
