module
public import DCH.Unified.Merger.SpineFront.FinalNodes
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.SpineFront
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront DisjointCoreWindow PerturbCmp Filter SpineCore
open TieBookWrapper (Heap Row Split Name volume)
open DCH.JoinDelete.Physical (Directory)
open scoped Classical

open ArchivePath TaggedLane Crossing
open CutList Extract
variable {root : ℕ} {I J : Inputs} {K G : Finset Point} {u u' : Name} {b flip : Bool}
  {p : Point} {xs : List Point} {h f owned ext : Heap} {s t : Full}
  {x data : Data} {a : Anchors} {lo hi : Loc} {rows : List (Bool × SiteData)} {l r : List ℕ}
  {vs : List Loc}
  (out : GuardedEdit root I J K G u u' b false p xs h f s t owned ext x data a lo hi rows l r vs)
variable {base g k dst before rawHeap : Heap} {tab : IncidentTable} {ws : Port → Word}
  (live : ViewGraph x root base g tab) (ov : SpineOverlay x g h)
  (bl : Blanked ext k (damageMask x a.pivot false tab ws))
  (same : ∀ i, archiveOff x root i → OffIndex x tab i → dst.lookup i = k.lookup i)
  {mid : Machine}
  (post : PostSlab root I J K G u b false p xs h f (low mid) owned before x a lo hi rows l r)
  (change : guardChange x a lo hi false xs before ext root vs)
include out live ov bl same post change
theorem GuardedEdit.deleteTagged (snap : Snapshot x lo a.pivot hi root ws)
    (edit : PerturbedEdit I K b p xs J G false) (d : Bool) :
    ∃ u, Tagged dst (data.lane d) u := by
  have ch := change
  rw [guardChange,ite_eq_right (by decide),(post.plan edit).side] at ch
  obtain ⟨patch,g',idx,e,m,step,dis,cells,eq,_,ready,ends⟩ := ch
  have reduce := out.reduced live ov bl same post change edit eq d
  have join := post.join step cells dis ready ends
  obtain ⟨pre,tail,span,now⟩ := out.model.span
  have mp : a.pivot ∈ x.lane b := by simp [span]
  by_cases side : d = b
  · subst d
    have chain := post.tagged b
    have free := no_jump (tab:=tab) live.graph post.logical (inAll mp) snap chain
    have old : x.lane b = (pre ++ [lo]) ++ a.pivot :: hi :: tail := by simp [span]
    rw [old] at chain free
    rw [now] at reduce ⊢
    exact reduced_changed join chain free (outside_span live.graph span) reduce
  have ne : d = !b := by cases d <;> cases b <;> first | rfl | contradiction
  subst d
  rw [out.model.other] at reduce ⊢
  have away {v w} (mv : v ∈ x.lane (!b)) (mw : w ∈ x.lane b) : v ≠ w := by
    rintro rfl
    exact side ((lane_side live.graph mv).symm.trans (lane_side live.graph mw))
  apply reduced_tagged (join.unchanged (post.tagged (!b)) ?_ ?_) reduce
  · exact fun v mv => mem_remaining.mpr ⟨inAll mv,away mv mp⟩
  intro v mv
  have off {w} (mw : w ∈ x.lane b) := mt (nodeInj live.graph (inAll mv) (inAll mw)).mp (away mv mw)
  exact ⟨off (by simp [span]),off (by simp [span])⟩

end DCH.Unified.Merger.SpineFront
