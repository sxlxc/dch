module
public import DCH.Unified.Merger.PhysMergerFinal.Provenance.Survive
public import DCH.Unified.Merger.PhysMergerFinal.Refinement.Runner
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Start.Bridge
open PointerMachine HeapFrame DCH.Merger
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open TieBookWrapper (Heap Row Name Split)
open PerturbCmp PhysMergerStep Overlay Filter ColumnRay MergerBands TwoPhaseEngine
open SpineFront.Lineage
open TaggedLane PointerBridgeSearch TaggedBridgeSearch
open DCH.Unified.JoinDelete (ifEq ifEq_true ifEq_false)
open SymbolicApply (TaggedPointRow)
open CertRefine.Seed (Contains)
open FingerTree24Mut (Step)
open scoped Classical

variable {root : ℕ} {I J : Inputs} {K G : Finset Point} {u : Name} {b flip : Bool}
  {p : Point} {xs : List Point} {h f : Heap} {src out : Memory} {mid : CursorMem}
  {w : Work root I J K G u b flip p xs h f src out}
variable {q z : Loc} {d dir : Bool} {τ : Params} {o : OwnerRec} {i j : ℕ} {x : Data}
open Set
open Launch (oldInner edited family)
set_option maxHeartbeats 800000
set_option maxRecDepth 4096

theorem retained (w : Work root I J K G u b flip p xs h f src out)
    (m : q ∈ w.x.lane d) (off : q ≠ w.a.pivot) : q ∈ w.data.lane d := by
  by_cases e : d = b
  · subst d
    obtain ⟨pre,tail,old,now⟩ := w.post.model.span
    simp [old,off] at m
    simp [now];tauto
  have eq : d = !b := by cases d <;> cases b <;> first | rfl | contradiction
  rw [eq,w.post.model.other,←eq]
  exact m

theorem contact_ne (m : o ∈ owners w.x) (safe : o ∉ damageOwners w.x w.lo w.a.pivot w.hi)
    (dir : Bool) : o.dst dir ≠ w.a.pivot := by
  intro h
  have hit : o ∈ byContact w.x w.a.pivot dir :=
    Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr m,h⟩
  apply safe
  apply Finset.mem_union_left
  cases dir
  · exact Finset.mem_union_left _ hit
  exact Finset.mem_union_right _ hit

theorem jump_owner (actual : Built w) (edit : PerturbedEdit I K b p xs J G flip)
    (hi : i < (w.data.lane d).length) (hj : j < (w.data.lane d).length)
    (arc : w.data.jump d i dir = some j) :
    ∃ o ∈ owners w.x, o ∉ damageOwners w.x w.lo w.a.pivot w.hi ∧
      (w.data.lane d)[i] = o.src dir ∧ (w.data.lane d)[j] = o.dst dir ∧
      o.dst dir ∈ w.x.lane d := by
  obtain ⟨raw,y,out,lanes,_⟩ := actual
  have mem : (w.data.lane d)[i] ∈ raw.lane d := by rw [←lanes];exact List.getElem_mem _
  have valid := SpineFront.Lineage.safe out.toOwnerEdit edit mem
  have lt : i < (path w.data d).length := by simpa [path_length,nodes] using hi
  have tag := w.post.tagged d
  have lk := tag.nodeRow i lt
  change w.ext.lookup (addr w.data d i) = _ at lk
  rw [show addr w.data d i = _ from at_node hi] at lk
  have key : linkWord (addr w.data d) (w.data.jump d i dir) = .ptr (w.data.lane d)[j].node := by
    rw [arc,linkWord,show addr w.data d j = _ from at_node hj]
  obtain ⟨o,m,off,old,dst,live,_⟩ := valid _ lk dir (w.data.lane d)[j].node (by cases dir <;> exact key)
  have after_ := retained w live (contact_ne m off dir)
  exact ⟨o,m,off,old,List.inj_on_of_nodup_map tag.nd (List.getElem_mem hj) after_ dst,live⟩

end DCH.Unified.Merger.PhysMergerFinal.Start.Bridge
