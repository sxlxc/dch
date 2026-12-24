module

public import Cslib.Algorithms.Lean.TimeM
public import DCH.Merger.CreateMarkerBlocks
import Mathlib.Tactic

/-! A local scan of old extents only visits the guards meeting the changed interval. Both unvisited lists are framed through the call. -/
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

structure Window (a b : ℝ) (l mid r : List CutGuard) : Prop where
  before : ∀g∈l,g.hi<a
  meets : ∀g∈mid,g.lo≤b ∧ a≤g.hi
  after_ : ∀g∈r,b<g.lo

theorem Window.sub (l mid r : List CutGuard) : mid.Sublist (l++mid++r) :=
  (List.sublist_append_right ..).trans (List.sublist_append_left ..)

theorem Window.split {old : List CutGuard} (ord : Ordered old) :
    ∃l mid r,old=l++mid++r ∧ Window a b l mid r := by
  induction old with
  | nil => exact ⟨[],[],[],rfl,by constructor <;> simp⟩
  | cons g gs ih =>
    obtain ⟨earlier,tail⟩ := List.pairwise_cons.mp ord
    by_cases low : g.hi<a
    · obtain ⟨l,mid,r,eq,w⟩ := ih tail
      refine ⟨g::l,mid,r,by simp [eq],?_,w.meets,w.after_⟩
      exact List.forall_mem_cons.mpr ⟨low,w.before⟩
    by_cases high : b<g.lo
    · refine ⟨[],[],g::gs,rfl,by simp,by simp,List.forall_mem_cons.mpr ⟨high,?_⟩⟩
      exact fun k kg => (high.trans_le g.width).trans (earlier _ kg)
    obtain ⟨l,mid,r,eq,w⟩ := ih tail
    have none : l=[] := by
      by_contra ne
      obtain ⟨k,m⟩ := List.exists_mem_of_ne_nil _ ne
      have ek := earlier k (eq.symm ▸ List.mem_append_left _ (List.mem_append_left _ m))
      exact low ((ek.trans_le k.width).trans (w.before k m))
    subst l
    exact ⟨[],g::mid,r,by simp [eq],by simp,List.forall_mem_cons.mpr
      ⟨⟨le_of_not_gt high,le_of_not_gt low⟩,w.meets⟩,w.after_⟩

theorem Window.outside (w : Window a b l mid r) {g : CutGuard} (wing : g∈l++r)
    {x : ℝ} (hx : x∈Icc a b) : x∉Icc g.lo g.hi := by
  intro hit
  rcases List.mem_append.mp wing with left|right
  · exact (w.before _ left).not_ge (hx.1.trans hit.2)
  · exact (w.after_ _ right).not_ge (hit.1.trans hx.2)

theorem Window.scan_saved (w : Window a b l mid r) (ord : Ordered (l++mid++r))
    (order : Increasing ms) (within : ∀p∈ms,p.1∈Icc a b) :
    (ShortcutGuardScan.scan mid ms).hit=(ShortcutGuardScan.scan (l++mid++r) ms).hit := by
  obtain ⟨sm,_,short,_⟩ := ShortcutGuardScan.spec mid ms (ord.sublist (sub ..)) order
  obtain ⟨sf,_,full,_⟩ := ShortcutGuardScan.spec _ ms ord order
  have mem (g) : g∈(ShortcutGuardScan.scan mid ms).hit ↔
      g∈(ShortcutGuardScan.scan (l++mid++r) ms).hit := by
    rw [short,full]
    constructor
    · exact fun m => ⟨(sub ..).subset m.1,m.2⟩
    · rintro ⟨gg,p,pm,h⟩
      refine ⟨?_,p,pm,h⟩
      simp only [List.mem_append] at gg
      rcases gg with (m|m)|m
      · exact (w.outside (List.mem_append_left _ m) (within p pm) h).elim
      · exact m
      · exact (w.outside (List.mem_append_right _ m) (within p pm) h).elim
  have s := ord.sublist (sm.trans (sub ..))
  have f := ord.sublist sf
  have uniq {xs : List CutGuard} (o : Ordered xs) : xs.Nodup :=
    o.imp (fun {u v} lt (eq : u=v) => lt.not_ge (eq ▸ v.width))
  exact ((List.perm_ext_iff_of_nodup (uniq s) (uniq f)).mpr mem).eq_of_pairwise
    (fun u v _ _ lt gt => (lt.not_ge ((v.width.trans gt.le).trans u.width)).elim) s f

end CreateShortcuts

end DCH.Merger
