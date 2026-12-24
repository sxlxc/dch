module
public import DCH.Unified.Merger.SpineFront.Retirement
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
  {p : Point} {xs : List Point} {h f owned ext : Heap} {s t : FrontMem}
  {x data : Data} {a : Anchors} {lo hi : Loc} {rows : List (Bool × SiteData)} {l r : List ℕ}
  {vs : List Loc}
  (out : PostFront root I J K G u u' b flip p xs h f s t owned ext x data a lo hi rows l r vs)
include out
theorem PostFront.cleared_slots :
    ∃ base g tab, ViewGraph x root base g tab ∧ SpineOverlay x g h ∧
    (∀ v ∈ x.all, Sweep.active a.pivot flip v →
      ∃ u : IncidentRec, u.addr = (tab v).addr ∧ ext.lookup u.addr = some (incidentRow u) ∧
        ∀ j : Fin 10, 4 ≤ j.val → ∀ i, Sweep.Want x lo a.pivot hi (ids rows) i →
          incidentRow u j ≠ .ptr i) ∧
    ∀ o ∈ damageOwners x lo a.pivot hi, ∀ col : Fin 4,
      let v := ![o.left,o.right,o.leftSrc,o.rightSrc] col
      Sweep.active a.pivot flip v →
      ∃ row, ext.lookup (tab v).addr = some row ∧ row (Fin.castAdd 6 col) = .nil := by
  obtain ⟨base,g,tab,ws,live,ov,snap,clear⟩ := out.indices
  obtain ⟨_,_,slab⟩ := out.slab
  have mp := inAll (anchor_lane slab.near (show a.pivot ∈ [lo,a.pivot,hi] by simp))
  refine ⟨_,_,_,live,ov,?_,?_⟩
  · intro v m ok
    obtain ⟨⟨u,eq,rd⟩,empty,_⟩ := clear v m ok
    exact ⟨u,eq,rd,empty _ (eq ▸ rd)⟩
  intro o mo col v ok
  have mv : v ∈ x.all := Job.mem (d:=⟨0,col,false⟩) live.graph (owners_mem mo)
  have alive : flip = true ∨ v.node ≠ a.pivot.node :=
    ok.imp_right fun ne => mt (nodeInj live.graph mv mp).mp ne
  obtain ⟨⟨u,eq,rd⟩,_,nil⟩ := clear v mv ok
  rw [eq] at rd
  exact ⟨_,rd,nil _ (snap.slots_clear tab mo col alive) _ rd⟩

end DCH.Unified.Merger.SpineFront
