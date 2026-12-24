module
public import DCH.Unified.Merger.TwoPhaseEngine.Ribbon.Face
import Mathlib.Tactic

/-! The two corners of a cut remain extreme points even when their raw guards are marked by different cuts. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.TwoPhaseEngine.Ribbon
open PointerMachine HeapFrame DCH.Merger DisjointCore DisjointCoreFront DisjointCoreWindow
open DisjointCoreTwoPhase PerturbCmp Overlay DisjointCoreCreate.Anchors Set
open TieBookWrapper (Heap)
open ColumnRay Wing
open scoped Classical
set_option maxHeartbeats 600000
set_option maxRecDepth 4096
variable {x : Data} {sd : Bool} {f : Heap} {τ : Params} {S T : Finset Point} {H : Finset Shortcut}
  {a b c d : Loc} {k j : Cut}

def meet (τ : Params) (a b : Loc) (k : Cut) :=
  meetPt (a.eval τ) (b.eval τ) (k.left.eval τ) (k.right.eval τ)

structure Crossing (T : Finset Point) (H : Finset Shortcut) (τ : Params) (a b : Loc) (k : Cut) : Prop where
  den : (homMeet (a.eval τ) (b.eval τ) (k.left.eval τ) (k.right.eval τ)).2.2 ≠ 0
  raw : (meet τ a b k).2 = lineYAt (a.eval τ) (b.eval τ) (meet τ a b k).1
  cut : (meet τ a b k).2 = lineYAt (k.left.eval τ) (k.right.eval τ) (meet τ a b k).1
  extreme : meet τ a b k ∈ ClippedChain T H

theorem Surface.raw_support (s : Surface x sd f τ T H)
    (pair : DisjointCoreCreate.Bridge.Consecutive (x.lane sd) a b) :
    ∀ q ∈ clippedRegion (upperClosure T) H, q.2 ≤ edgeHeight (a.eval τ) (b.eval τ) q.1 :=
  fun q m => upperEdge_support (pair.eval s.lane.chain.order) q (mem_clippedRegion.mp m).1

theorem Surface.cut_support (s : Surface x sd f τ T H) (mk : k ∈ x.cuts sd) :
    ∀ q ∈ clippedRegion (upperClosure T) H,
      q.2 ≤ edgeHeight (k.left.eval τ) (k.right.eval τ) q.1 := by
  intro q m
  rw [←s.region] at m
  exact (mem_clippedRegion.mp m).2 _ (s.cut_eval mk).2

theorem Surface.crossing (s : Surface x sd f τ T H)
    (pair : DisjointCoreCreate.Bridge.Consecutive (x.lane sd) a b) (mk : k ∈ x.cuts sd)
    (den : (homMeet (a.eval τ) (b.eval τ) (k.left.eval τ) (k.right.eval τ)).2.2 ≠ 0)
    (raw : (meet τ a b k).2 = lineYAt (a.eval τ) (b.eval τ) (meet τ a b k).1)
    (cut : (meet τ a b k).2 = lineYAt (k.left.eval τ) (k.right.eval τ) (meet τ a b k).1)
    (bounds : (meet τ a b k).1 ∈ Icc (a.eval τ).1 (b.eval τ).1) :
    Crossing T H τ a b k := by
  obtain ⟨span,eq⟩ := s.roof_on_edge pair bounds
  have mem : meet τ a b k ∈ upperClosure T := closure_iff_roof.mpr ⟨span,(raw.trans eq.symm).le⟩
  let t : Shortcut := ⟨k.left.eval τ,k.right.eval τ,s.valid k mk⟩
  have col : (meet τ a b k).2 = t.height (meet τ a b k).1 := cut.trans (shortcut_height_eq t _).symm
  have hit : (meet τ a b k).1 ∈ t.extent (upperClosure T) := by
    change ((meet τ a b k).1,t.height (meet τ a b k).1) ∈ upperClosure T
    rwa [←col]
  rw [←Shortcut.extent_survives (s.cut_eval mk).2 s.apart,s.region] at hit
  change ((meet τ a b k).1,t.height (meet τ a b k).1) ∈ clippedRegion (upperClosure T) H at hit
  rw [←col] at hit
  exact ⟨den,raw,cut,corner hit (s.raw_support pair) (s.cut_support mk) raw cut
    (pair.eval s.lane.chain.order).2.2.1 (s.valid k mk) den⟩

theorem Surface.left_crossing (s : Surface x sd f τ T H)
    (pair : DisjointCoreCreate.Bridge.Consecutive (x.lane sd) a b) (mk : k ∈ x.cuts sd)
    (lo : a.shortcut ≠ some k.addr) (hi : b.shortcut = some k.addr) :
    Crossing T H τ a b k ∧ (a.eval τ).1 ≤ (meet τ a b k).1 ∧
      (meet τ a b k).1 < (b.eval τ).1 := by
  obtain ⟨den,l,r,raw,cut,_⟩ := corner_of_cross (pair.eval s.lane.chain.order).2.2.1 (s.valid k mk)
    (le_of_not_gt fun bad => lo ((s.above mk pair.mem.1).mpr bad))
    ((s.above mk pair.mem.2).mp hi)
  exact ⟨s.crossing pair mk den raw cut ⟨l,r.le⟩,l,r⟩

theorem Surface.right_crossing (s : Surface x sd f τ T H)
    (pair : DisjointCoreCreate.Bridge.Consecutive (x.lane sd) a b) (mk : k ∈ x.cuts sd)
    (lo : a.shortcut = some k.addr) (hi : b.shortcut ≠ some k.addr) :
    Crossing T H τ a b k ∧ (a.eval τ).1 < (meet τ a b k).1 ∧
      (meet τ a b k).1 ≤ (b.eval τ).1 := by
  obtain ⟨den,l,r,raw,cut,_⟩ := corner_of_cross_right (pair.eval s.lane.chain.order).2.2.1 (s.valid k mk)
    ((s.above mk pair.mem.1).mp lo)
    (le_of_not_gt fun bad => hi ((s.above mk pair.mem.2).mpr bad))
  exact ⟨s.crossing pair mk den raw cut ⟨l.le,r⟩,l,r⟩

end DCH.Unified.Merger.TwoPhaseEngine.Ribbon
