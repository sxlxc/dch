module
public import DCH.Unified.Merger.PhysMergerFinal.Bridge.Solve
public import DCH.Unified.Merger.PhysMergerFinal.Launch.Inner
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Start.Bridge
open PointerMachine HeapFrame DCH.Merger
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open TieBookWrapper (Heap Row Name Split)
open PerturbCmp PhysMergerStep Overlay Filter ColumnRay MergerBands TwoPhaseEngine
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

open DisjointCoreBack LocalSearch GuardWindowBridge Schedule
variable {div : Heap} {east : Bool} {item : Event}

theorem in_pool (w : Work root I J K G u b flip p xs h f src out) (d : Bool) :
    InPool (w.data.lane d) J.points := by
  intro v m
  apply CutList.active_source (I:=J) (b:=d) (K:=G) (Finset.Subset.refl _)
  rw [←w.post.model.src]
  exact List.mem_map_of_mem m

theorem backing (split : Split (div ∪ (w.ext ∪ f)) div (w.ext ∪ f)) (m : i ∈ div) :
    Backing w.data w.ext (div ∪ (w.ext ∪ f)) J.points i := by
  refine ⟨?_,w.post.tagged,?_,in_pool w,fun n => split.sep _ m (Finmap.mem_union.mpr (.inl n))⟩
  · intro k r rd
    have hit : k ∈ w.ext ∪ f := Finmap.mem_union.mpr (.inl (Finmap.mem_of_lookup_eq_some rd))
    rw [Finmap.lookup_union_right (fun a => split.sep _ a hit)]
    exact (show Split (w.ext ∪ f) w.ext f from ⟨rfl,w.post.disjoint⟩).read rd
  intro d v mv
  obtain ⟨r,rd,_,mk,_⟩ := w.post.nodes d v mv
  exact ⟨r,rd,mk⟩

theorem front_equiv (ctx : Stage2Input τ (frontSource w.post))
    (e : EdgeEquality (oldInner w τ) (edited w τ) (family w τ)) :
    e.point ∈ (painted τ J G).equalities := by
  rw [Inputs.equalities_sides _ (!b),Bool.not_not]
  exact ⟨e.front,(front_unchanged (fun k m => (ctx.fr.cuts k m).shrink Set.Subset.rfl
    ctx.fr.shrink) e.inner).mp e.facing⟩

theorem Position.lane {l r : List Loc} {v : Loc} {d' : Bool} {g : Heap} {pool : Finset Point}
    (pos : Position x item d l r) (bk : Backing x h g pool i)
    (ptr : item.row 0 = .ptr v.node) (mv : v ∈ x.lane d') : d = d' := by
  obtain ⟨_,rd,left⟩ := pos.left
  obtain ⟨u,mu,eq⟩ := left.mem
  exact bk.apart mu mv (eq.trans (Word.ptr.inj (rd.symm.trans ptr)))

end DCH.Unified.Merger.PhysMergerFinal.Start.Bridge
