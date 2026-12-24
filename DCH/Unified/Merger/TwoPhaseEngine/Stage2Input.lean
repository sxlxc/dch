module
public import DCH.Unified.Merger.TwoPhaseEngine.SingleCuts
public import DCH.Unified.Merger.TwoPhaseEngine.PreparePatch
public import DCH.Unified.Merger.SpineFront.PostFront
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.TwoPhaseEngine
open PointerMachine HeapFrame DCH.Merger
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open TieBookWrapper (Heap Row Split Name)
open DCH.JoinDelete.Physical (Directory)
open PerturbCmp PhysMergerStep Historical Overlay Filter
open scoped Classical

variable {D : Directory} {r : ℕ} {I J : Inputs} {K G : Finset Point} {u : Name}
  {b flip : Bool} {p : Point} {xs : List Point} {f : Heap} {s : Opening.Mem} {τ : Params}
  {scan : StageSource r I J K G b flip p xs f}

open CutList RetireQueue DCH.Unified.JoinDelete

/-- The scan indexes the historical splice and patch. All physical reads
refer to the current split. No equality to the scan's heap is required. -/
structure Stage2Input (τ : Params) (scan : StageSource r I J K G b flip p xs f)
    extends EngineInput τ scan where
  ext : Heap
  caller : Split frame ext f
  pins : SpineFront.SurvivingCutPins scan.data ext
  lanes : ∀ d, (scan.data.lane d).map Loc.point = DisjointCore.source J G d ∧
    (∃ j, TaggedLane.Tagged frame (scan.data.lane d) j) ∧
    ∀ v ∈ scan.data.lane d, TaggedLane.ViewLive frame v (SpineFront.Sheltered (scan.data.lane d) v)
  blank : ∀ i : Fin 10, i.val ≤ 3 → saved state (Emit.source i) = .nil
  contiguous : ∃ pre post, SpineCore.spine scan.x = pre ++ (toSlab.sites ++ post)

theorem Stage2Input.split_heap (e : Stage2Input τ scan) :
    Split e.state.heap e.owned (e.ext ∪ f) := e.caller.eq ▸ e.split

theorem Stage2Input.pin_read (e : Stage2Input τ scan) :
    SpineFront.SurvivingCutPins scan.data e.state.heap := by
  have sub : CertRefine.Seed.Contains e.ext e.state.heap :=
    fun _ _ rd => ColumnRay.included e.split.eq e.split.sep _ _ (e.caller.read rd)
  intro d c m
  obtain ⟨⟨l,r⟩,a,b,br,⟨u,v,lu,lv,ua,vb⟩,row,lk,fields⟩ := e.pins d c m
  exact ⟨⟨sub _ _ l,sub _ _ r⟩,a,b,br,⟨u,v,sub _ _ lu,sub _ _ lv,ua,vb⟩,
    row,sub _ _ lk,fields⟩

theorem Stage2Input.direct_forces_empty (e : Stage2Input τ scan) (d : Bool) :
    Direct.Live scan.data e.frame d → scan.data.cuts d = [] := by
  intro live
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro c mc
  obtain ⟨_,_,lk⟩ := live.cut _ mc
  obtain ⟨_,_,_,_,_,_,rd,_,_,pin,_⟩ := e.pins _ _ mc
  obtain rfl := Option.some.inj ((e.caller.read rd).symm.trans lk)
  cases pin

end DCH.Unified.Merger.TwoPhaseEngine
