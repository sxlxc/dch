module
public import DCH.Unified.Merger.SpineFront.PassageBracket
import Mathlib.Tactic

/-! Guard observations before the final two cache writes. The same observation can be carried across a change of heap that preserves cut rows. -/
@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.SpineFront
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront DisjointCoreWindow PerturbCmp Filter SpineCore
open TieBookWrapper (Heap Row Split Name volume)
open DCH.JoinDelete.Physical (Directory)
open scoped Classical
open DisjointCoreCreate.Bridge Extract CutList

namespace Passage

def guard (lo p hi : Loc) (vs : List Loc) (c : Cut) (east : Bool) (v : Loc) :=
  if p.shortcut = some c.addr then (picked lo p hi vs east).getD v else v

def Adjusted (y : Data) (g : Heap) (lo p hi : Loc) (vs : List Loc) :=
  ∀ d, ∀ c ∈ y.cuts d,
    p.shortcut ≠ some c.left.cache ∧ p.shortcut ≠ some c.right.cache ∧
    ∃ v w, Bracket (y.lane d) c (guard lo p hi vs c false v) (guard lo p hi vs c true w) ∧
      PinnedRow g c v w

theorem Adjusted.rows {y : Data} {g k : Heap} {lo p hi : Loc} {vs : List Loc}
    (a : Adjusted y g lo p hi vs)
    (keep : ∀ d, ∀ c ∈ y.cuts d, ∀ v w, PinnedRow g c v w → PinnedRow k c v w) :
    GuardRows y (patch k lo p hi vs) := by
  intro d c mc
  obtain ⟨l,r,v,w,br,row⟩ := a d c mc
  exact ⟨_,_,br,pinned (keep d c mc v w row) l r _ _ _⟩

end Passage
open Passage

variable {root : ℕ} {I J : Inputs} {K G : Finset Point} {u : Name} {b flip : Bool}
  {p : Point} {xs : List Point} {h f owned ext : Heap} {s : ArchivePath.State}
  {x y : Data} {a : Anchors} {lo hi : Loc} {rows : List (Bool × SiteData)} {l r : List ℕ}
  {vs : List Loc} {c z : Cut}
  (post : PostSlab root I J K G u b flip p xs h f s owned ext x a lo hi rows l r)
  (out : Forecast x y I J K G b flip a lo hi xs vs)

include post out

theorem Forecast.adjusted (edit : PerturbedEdit I K b p xs J G flip)
    (pts : vs.map Loc.point = packet flip b xs)
    (tips : ∀ c ∈ y.cuts b, ∀ q ∈ [c.left.point,c.right.point],
      q ∈ (y.lane b).map Loc.point → q ∈ (x.lane b).map Loc.point) :
    Adjusted y (repaired ext lo a.pivot hi vs) lo a.pivot hi vs := by
  intro d c mc
  obtain ⟨z,mz,addr,left,right⟩ := out.cuts d c mc
  have old := (retained_mem.mp mz).1
  have pivot := anchor_lane post.near (by simp : a.pivot ∈ [lo,a.pivot,hi])
  have safe {w : Loc} (read : ext.lookup w.cache = some (cutPointRow w.point)) :
      a.pivot.shortcut ≠ some w.cache := by
    intro hit
    obtain ⟨_,lk,_,ptr⟩ := post.cut_access pivot hit
    obtain rfl := Option.some.inj (lk.symm.trans read)
    exact Cut.no_ptr ptr
  obtain ⟨⟨l0,r0⟩,_⟩ := post.definitions old
  refine ⟨by rw [left];exact safe l0,by rw [right];exact safe r0,?_⟩
  by_cases owner : a.pivot.shortcut = some c.addr
  · obtain ⟨_,_,_,live,_⟩ := post.input
    have hit := live.graph.shortcut _ (inAll pivot) _ (owner.trans (congrArg some addr))
    rw [lane_side live.graph pivot] at hit
    obtain rfl := cut_side live.graph old hit
    obtain ⟨defs,v,w,br,pins⟩ := post.repointed old (westGuard lo hi vs) (eastGuard lo hi vs)
    have next := out.picked_bracket post edit tips mc old addr left right owner br
    have l : v ≠ a.pivot := by rintro rfl;exact br.neLeft (owner.trans (congrArg some addr))
    have r : w ≠ a.pivot := by rintro rfl;exact br.neRight (owner.trans (congrArg some addr))
    simp only [fallback,ite_eq_right l,ite_eq_right r] at pins
    refine ⟨v,w,by simpa only [Passage.guard,owner,ite_true] using next,?_,?_⟩
    · unfold Definitions;rw [left,right];exact defs
    rw [addr,left,right];exact pins
  obtain ⟨v,w,br,pin⟩ := out.retained_guard_row post edit pts mc (by
    rintro rfl;exact tips c mc) (fun _ h => (owner h).elim)
  exact ⟨v,w,by simpa only [Passage.guard,ite_eq_right owner] using br,pin⟩

theorem Forecast.adjusted_history (edit : PerturbedEdit I K b p xs J G flip)
    (pts : vs.map Loc.point = packet flip b xs)
    (history : HistoricalTips x I K b) :
    Adjusted y (repaired ext lo a.pivot hi vs) lo a.pivot hi vs :=
  out.adjusted post edit pts (fun _ mc _ m => out.no_return history mc m)

end DCH.Unified.Merger.SpineFront
