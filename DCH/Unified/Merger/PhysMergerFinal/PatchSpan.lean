module
public import DCH.Unified.Merger.PhysMergerFinal.OldQuery
public import DCH.Unified.Merger.PhysMergerFinal.CopiedFrame
public import DCH.Unified.Merger.PhysMergerFinal.CrossingBank
import Mathlib.Tactic

/-! Relate the physical locator interval to the geometric patch. The
strict order on the lane fixes the two indices independently of the
choice of witnesses in the geometric description. -/
@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Start
open PointerMachine HeapFrame DCH.Merger
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open TieBookWrapper (Heap Row Name Split)
open PerturbCmp PhysMergerStep Overlay Filter ColumnRay MergerBands TwoPhaseEngine
open scoped Classical

variable {root : ℕ} {I J : Inputs} {K G : Finset Point} {u : Name} {b flip : Bool}
  {p : Point} {xs : List Point} {h f : Heap} {s out : Memory} {t : CursorMem}
  (w : Work root I J K G u b flip p xs h f s out)

private theorem index_eq {lane a c d e : List Loc} {v y : Loc} {τ : Params} {T : Finset Point}
    (chain : ChainAt lane τ T) (one : lane = a ++ v :: c)
    (two : lane = d ++ y :: e) (eq : v.point = y.point) : a.length = d.length := by
  have l : a.length < lane.length := by simp [one]
  have r : d.length < lane.length := by simp [two]
  have v₀ : lane[a.length] = v := by simp [one]
  have y₀ : lane[d.length] = y := by simp [two]
  have same : (lane[a.length].eval τ).1 = (lane[d.length].eval τ).1 := by
    rw [v₀,y₀,Loc.eval,Loc.eval,eq]
  exact le_antisymm (le_of_not_gt fun lt => (chain.lt r l lt).ne same.symm)
    (le_of_not_gt fun lt => (chain.lt l r lt).ne same)

theorem Work.patch_length : w.vs.length = xs.length := by
  obtain ⟨_,e,_⟩ := w.ordered.exists
  have chain : ChainAt (w.data.lane b) _ _ := e.chains b
  obtain ⟨patch⟩ := w.post.patch
  obtain ⟨pre,tail,_,span⟩ := w.post.model.span
  have seq : w.data.lane b = pre ++ w.lo :: (w.vs ++ w.hi :: tail) := by simp [span]
  have lo := index_eq chain patch.cut seq patch.low
  have hi := index_eq chain (a:=patch.pre ++ patch.west :: patch.fresh) (c:=patch.post)
    (d:=pre ++ w.lo :: w.vs) (e:=tail) (v:=patch.east) (y:=w.hi)
    (by simp [patch.cut]) (by simp [seq]) patch.high
  have len := patch.length
  simp only [PatchRows.rows,List.length_append,List.length_cons,List.length_nil] at hi len
  omega

theorem Work.slice {frame : Heap} (inc : CertRefine.Seed.Contains w.ext frame) :
    (∃ pre post, w.data.lane b = pre ++ w.lo :: (w.vs ++ w.hi :: post)) ∧
    ∀ v ∈ w.lo :: (w.vs ++ [w.hi]), ∃ row, frame.lookup v.cache = some row ∧ row 6 = .ptr v.addr := by
  obtain ⟨pre,tail,_,span⟩ := w.post.model.span
  refine ⟨⟨pre,tail,by simp [span]⟩,?_⟩
  intro v hit
  have mem : v ∈ w.data.lane b := by simp at hit; simp [span]; tauto
  obtain ⟨_,lk,_,_,_,ptr⟩ := front_cache w.post inc b v mem
  exact ⟨_,lk,ptr⟩

theorem Work.slice_edge {τ : Params} {T : Finset Point} {a d : Loc}
    (chain : ChainAt (w.data.lane b) τ T)
    (adj : ∃ first last, w.lo :: (w.vs ++ [w.hi]) = first ++ a :: d :: last) :
    a ∈ w.lo :: (w.vs ++ [w.hi]) ∧ d ∈ w.lo :: (w.vs ++ [w.hi]) ∧
    (⟨a.eval τ,d.eval τ⟩ : Overlay.Edge) ∈ edges (UpperChain T) := by
  obtain ⟨pre,tail,_,span⟩ := w.post.model.span
  obtain ⟨first,last,pair⟩ := adj
  have seq : w.data.lane b = pre ++ (w.lo :: (w.vs ++ [w.hi])) ++ tail := by simp [span]
  rw [pair] at seq
  have path : UpperChain T = ((pre++first).map (Loc.eval τ)) ++
      a.eval τ :: d.eval τ :: (last++tail).map (Loc.eval τ) := by simp [←chain.order,seq]
  refine ⟨by rw [pair];simp,by rw [pair];simp,?_⟩
  rw [path,edges_append]
  exact List.mem_append_right _ List.mem_cons_self

end DCH.Unified.Merger.PhysMergerFinal.Start
