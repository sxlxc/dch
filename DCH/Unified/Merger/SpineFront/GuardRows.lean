module
public import DCH.Unified.Merger.SpineFront.GuardPacket
import Mathlib.Tactic


@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.SpineFront
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront DisjointCoreWindow PerturbCmp Filter SpineCore
open TieBookWrapper (Heap Row Split Name volume)
open DCH.JoinDelete.Physical (Directory)
open scoped Classical
open Extract CutList

variable {root : ℕ} {I J : Inputs} {K G : Finset Point} {u : Name} {b flip : Bool}
  {p : Point} {xs : List Point} {h f owned ext : Heap} {s : ArchivePath.State}
  {x y : Data} {a : Anchors} {lo hi : Loc} {rows : List (Bool × SiteData)} {l r : List ℕ}
  {vs : List Loc} {c z : Cut}
  (post : PostSlab root I J K G u b flip p xs h f s owned ext x a lo hi rows l r)
  (out : Forecast x y I J K G b flip a lo hi xs vs)

include post out

theorem Forecast.retained_guard_row (edit : PerturbedEdit I K b p xs J G flip)
    (pts : vs.map Loc.point = packet flip b xs)
    {d : Bool} (mc : c ∈ y.cuts d)
    (tips : d = b → ∀ q ∈ [c.left.point,c.right.point],
      q ∈ (y.lane b).map Loc.point → q ∈ (x.lane b).map Loc.point)
    (clipped : d = b → a.pivot.shortcut = some c.addr → ∀ t ∈ vs, t.shortcut = some c.addr) :
    ∃ l r, Bracket (y.lane d) c l r ∧ PinnedRow (repaired ext lo a.pivot hi vs) c l r := by
  obtain ⟨z,mz,addr,left,right⟩ := out.cuts d c mc
  have old := (retained_mem.mp mz).1
  obtain ⟨defs,v,w,br,pins⟩ := post.repointed old (westGuard lo hi vs) (eastGuard lo hi vs)
  refine ⟨fallback a.pivot (westGuard lo hi vs) v, fallback a.pivot (eastGuard lo hi vs) w,?_,?_,?_⟩
  case refine_2 => unfold Definitions;rw [left,right];exact defs
  case refine_3 => rw [addr,left,right];exact pins
  by_cases side : d = b
  · subst d
    obtain ⟨pre,tail,past,current⟩ := out.span
    obtain ⟨west,east⟩ := post.signal old br
    have run : ∀ᶠ τ in levels, Covers τ (y.lane b) c
        (fallback a.pivot (westGuard lo hi vs) v)
        (fallback a.pivot (eastGuard lo hi vs) w) := by
      filter_upwards [br.run,out.packet_run post edit pts mc old addr left right
        (clipped rfl)] with τ prev valid
      have before : Bracket (x.lane b) c v w := by
        refine ⟨br.left,br.right,?_,?_,?_,?_,?_,?_⟩
        · rw [addr];exact br.neLeft
        · rw [addr];exact br.neRight
        · rw [left];exact br.leftTip
        · rw [right];exact br.rightTip
        · rw [addr];exact br.nonempty
        rw [addr];exact br.run
      rw [←addr] at west east
      exact valid.1.transfer past current prev.1 valid.2 before (by rw [addr];exact prev.2) west east
    have keep (q alt : Loc) (m : q.point ∈ (y.lane b).map Loc.point) :
        (fallback a.pivot alt q).point = q.point := by
      have ne : q ≠ a.pivot := by rintro rfl;exact out.off post edit pts m
      rw [fallback,ite_eq_right ne]
    obtain ⟨_,l,r,nl,nr,_⟩ := run.exists
    refine ⟨l,r,nl,nr,?_,?_,out.hit edit.pivot.2.2.2 mc,run.mono fun _ h => h.2.2.2.2⟩
    · intro m
      have tip : v.point = c.left.point := by
        have mem := tips rfl _ (by simp : c.left.point ∈ [c.left.point,c.right.point]) m
        rw [left] at mem ⊢
        exact br.leftTip mem
      exact (keep v _ (tip.symm ▸ m)).trans tip
    intro m
    have tip : w.point = c.right.point := by
      have mem := tips rfl _ (by simp : c.right.point ∈ [c.left.point,c.right.point]) m
      rw [right] at mem ⊢
      exact br.rightTip mem
    exact (keep w _ (tip.symm ▸ m)).trans tip
  obtain ⟨_,_,_,live,_⟩ := post.input
  have diff (q : Loc) (m : q ∈ x.lane d) : q ≠ a.pivot := by
    rintro rfl
    exact side ((lane_side live.graph m).symm.trans
      (lane_side live.graph (anchor_lane post.near (by simp : a.pivot ∈ [lo,a.pivot,hi]))))
  have same : y.lane d = x.lane d := by
    have other : d = !b := by cases d <;> cases b <;> first | rfl | contradiction
    rw [other,out.other]
  rw [same,fallback,fallback,ite_eq_right (diff v br.left),ite_eq_right (diff w br.right)]
  refine ⟨br.left,br.right,?_,?_,?_,?_,?_,?_⟩
  · rw [addr];exact br.neLeft
  · rw [addr];exact br.neRight
  · rw [left];exact br.leftTip
  · rw [right];exact br.rightTip
  · rw [addr];exact br.nonempty
  rw [addr];exact br.run

/-- Updating the two guards requires only the physical pins and the
geometry of surviving cuts on the edited side. The other lane is unchanged. -/
theorem Forecast.retained_guard_rows (edit : PerturbedEdit I K b p xs J G flip)
    (pts : vs.map Loc.point = packet flip b xs)
    (retained : RetainedGuards x y b a.pivot vs) :
    GuardRows y (repaired ext lo a.pivot hi vs) := by
  intro d c mc
  exact out.retained_guard_row post edit pts mc
    (by rintro rfl;exact retained.tips c mc)
    (by rintro rfl;exact retained.clipped c mc)

/-- In particular, arbitrary replacement packets work on an input
where both endpoints of every edited-side shortcut are still present. -/
theorem Forecast.chord_guard_rows (edit : PerturbedEdit I K b p xs J G flip)
    (pts : vs.map Loc.point = packet flip b xs) (chords : Chords x b) :
    GuardRows y (repaired ext lo a.pivot hi vs) :=
  out.retained_guard_rows post edit pts (out.chord_guards post edit pts chords)

end DCH.Unified.Merger.SpineFront
