module

public import Cslib.Algorithms.Lean.TimeM
public import DCH.Merger.CreateWindowSpacing
public import DCH.Merger.CreateWindowWrites
import Mathlib.Tactic

/-! Composing repairs on disjoint intervals. A changed family agrees with the previous one on every column outside its open window, including the shared limit. -/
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

structure Agrees (T : Finset Point) (H K : Finset Shortcut) (x : ℝ) : Prop where
  cuts : ∀k,x∈k.extent (upperClosure T) → (k∈H ↔ k∈K)
  vertices : ∀p : Point,p.1=x → (p∈ClippedChain T H ↔ p∈ClippedChain T K)
  contacts : ∀p : Point,p.1=x → (p∈frontier (clippedRegion (upperClosure T) H) ↔
      p∈frontier (clippedRegion (upperClosure T) K))

theorem Agrees.refl : Agrees T H H x := ⟨fun _ _ => .rfl,fun _ _ => .rfl,fun _ _ => .rfl⟩

theorem Agrees.symm (s : Agrees T H K x) : Agrees T K H x :=
  ⟨fun k m => (s.cuts k m).symm,fun p e => (s.vertices p e).symm,fun p e => (s.contacts p e).symm⟩

theorem Agrees.trans (s : Agrees T H K x) (t : Agrees T K N x) : Agrees T H N x :=
  ⟨fun k m => (s.cuts k m).trans (t.cuts k m),
    fun p e => (s.vertices p e).trans (t.vertices p e),
    fun p e => (s.contacts p e).trans (t.contacts p e)⟩

theorem Changes.agree (d : Changes T H K a b) (off : x∉Ioo a b) : Agrees T H K x := by
  constructor
  · intro k hit
    exact ⟨fun u => Classical.byContradiction fun n => off (d.retired k u n hit),
      fun u => Classical.byContradiction fun n => off (d.fresh k u n hit)⟩
  · rintro p rfl
    exact ⟨d.vertex off,d.symm.vertex off⟩
  · rintro p rfl
    exact ⟨d.front off,d.symm.front off⟩

theorem Extents.separate (index : Extents T H old) :
    (H : Set Shortcut).PairwiseDisjoint (fun k => k.extent (upperClosure T)) := by
  intro k mk h mh ne
  obtain ⟨g,mg,rfl⟩ := (index.members _).mp mk
  obtain ⟨f,mf,rfl⟩ := (index.members _).mp mh
  change Disjoint (g.cut.extent (upperClosure T)) (f.cut.extent (upperClosure T))
  rw [index.geometry _ mg,index.geometry _ mf]
  refine Set.disjoint_left.mpr ?_
  intro y low high
  rcases ordered_alternatives index.order mg mf with eq|less|more
  · exact ne (congrArg CutGuard.cut eq)
  · exact less.not_ge (high.1.trans low.2)
  · exact more.not_ge (low.1.trans high.2)

theorem Extents.geometry_unique (idx : Extents T H old) (other : Extents T K next)
    {f : CutGuard} (mg : g∈old) (mf : f∈next) (eq : g.cut=f.cut) : g=f := by
  have same := (idx.geometry _ mg).symm.trans (eq.symm ▸ other.geometry _ mf)
  have first : g.lo∈Icc f.lo f.hi := same ▸ (show g.lo∈Icc g.lo g.hi from ⟨le_rfl,g.width⟩)
  have last : g.hi∈Icc f.lo f.hi := same ▸ (show g.hi∈Icc g.lo g.hi from ⟨g.width,le_rfl⟩)
  have low : f.lo∈Icc g.lo g.hi := same.symm ▸ (show f.lo∈Icc f.lo f.hi from ⟨le_rfl,f.width⟩)
  have high : f.hi∈Icc g.lo g.hi := same.symm ▸ (show f.hi∈Icc f.lo f.hi from ⟨f.width,le_rfl⟩)
  have lo := first.1.antisymm low.1
  have hi := last.2.antisymm high.2
  cases g
  cases f
  congr
  exact lo.symm

theorem Agrees.extent (at_ : Agrees T H K x) (idx : Extents T H old) (other : Extents T K next)
    (mg : g∈old) (hit : x∈Icc g.lo g.hi) : g∈next := by
  have mem := (at_.cuts g.cut ((idx.geometry g mg).symm ▸ hit)).mp ((idx.members _).mpr ⟨g,mg,rfl⟩)
  obtain ⟨f,mf,eq⟩ := (other.members _).mp mem
  exact (other.geometry_unique idx mf mg eq) ▸ mf

end CreateShortcuts

end DCH.Merger
