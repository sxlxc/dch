module
public import DCH.Unified.Merger.TwoPhaseEngine.ForwardOrigins
public import DCH.Unified.Merger.TwoPhaseEngine.EngineInputBridge
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.TwoPhaseEngine
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open TieBookWrapper (Heap Row Split)
open PerturbCmp Overlay MergerBands CertRefine ColumnRay
open scoped Classical


open DCH.Merger.Physical BridgeCode DisjointCoreBack Historical PhysMergerStep
namespace Replay

private theorem paid {I J : Inputs} {b d : Bool} {L : List Point} {p : Point}
    {S T : Finset Point} {H : Finset Shortcut} {es : List (PhaseEvent S T H)}
    {new : Finset Point} (step : PosState.TicketStep I d p L J)
    (src : S = (J.side b).toFinset) (dst : T = (J.side (!b)).toFinset)
    (stored : PhaseEvent.selections es ⊆ new) (old : Finset Point) :
    consumedOrigins I J L old new b ((PhaseEvent.selections es \ old) \ L.toFinset) := by
  intro z m
  obtain ⟨m,off⟩ := Finset.mem_sdiff.mp m
  obtain ⟨sel,unused⟩ := Finset.mem_sdiff.mp m
  have chosen := stored sel
  have prior : z ∉ L := fun h => off (List.mem_toFinset.mpr h)
  obtain ⟨alive,inside⟩ := CellTrace.selection_inside sel
  rw [src,List.mem_toFinset] at alive
  rw [dst] at inside
  obtain ⟨_,legal,rfl,_⟩ := step
  have was : z ∈ I.side b := by
    cases d <;> cases b <;> first | exact alive | exact (splice_mem_source p L _ alive).resolve_right prior
  have shrink : upperClosure ((I.replace d p L).side (!b)).toFinset ⊆
      upperClosure (I.side (!b)).toFinset := by
    cases d <;> cases b <;> first | exact Set.Subset.rfl | exact legal.shrinking
  refine ⟨prior,.inr ?_⟩
  simp only [departureCredit,phase,List.mem_toFinset,alive,inside,was,interior_mono shrink inside,
    chosen,unused,not_true_eq_false,↓reduceIte]
  decide

theorem reverse_marked {S T U : Finset Point} {H : Finset Shortcut} {τ : Params}
    {W : EdgeWindows S U} {js : List (Refine.Job S T H)} {ys : List SiteData} {es}
    (forest : Refine.Forest W τ js ys es) : PhaseEvent.selections es ⊆ Second.marked τ ys := by
  suffices ∀ new, Refine.RecordsSelections τ ys new → PhaseEvent.selections es ⊆ new by
    refine this _ ?_
    intro z hz d hd k
    exact List.mem_toFinset.mpr (List.mem_filterMap.mpr ⟨d,List.mem_flatMap.mpr ⟨z,hz,hd⟩,by simp [k]⟩)
  induction forest with
  | nil => simp [PhaseEvent.selections]
  | cons valid run rows _ ih =>
    intro new write
    rw [selected_events_append]
    exact Finset.union_subset (ih _ (fun _ m => write _ (List.mem_append_left _ m)))
      ((run.events valid.2.1).2.2.kept.trans
        (Refine.kept rows (fun _ m => write _ (List.mem_append_right _ m))))

variable {r : ℕ} {I J : Inputs} {K G : Finset Point} {b flip : Bool}
  {p : Point} {xs : List Point} {f : Heap} {scan : StageSource r I J K G b flip p xs f}
  {start : State} {frame : Heap} {limit : ℕ}

def Ticket (τ : Params) (_scan : StageSource r I J K G b flip p xs f) :=
  PosState.TicketStep (painted τ I K) b (TieBookWrapper.winner τ I K p)
    ((DisjointCoreFront.packet flip b xs).map (TaggedPoint.eval τ)) (painted τ J G)

theorem charges (d : HandoffData start scan frame limit) (step : Ticket d.τ scan)
    {ys edit es} (forest : Refine.Forest d.windows d.τ (Second.jobs d.blocks ys) edit es) :
    let L := d.history.view.fresh
    let write := Second.marked d.τ (d.zs.reverse ++ edit)
    ∀ old, consumedOrigins (painted d.τ I K) (painted d.τ J G) L old write (!b)
        ((PhaseEvent.selections d.recorded.events \ old) \ L.toFinset) ∧
      consumedOrigins (painted d.τ I K) (painted d.τ J G) L old write b
        ((PhaseEvent.selections es \ old) \ L.toFinset) := by
  intro L write old
  have ticket : PosState.TicketStep (painted d.τ I K) b (TieBookWrapper.winner d.τ I K p) L
      (painted d.τ J G) := by rw [show L = _ from d.history.fresh];exact step
  have rows := d.stack.models.1
  rw [List.reverse_reverse] at rows
  have forward := (d.recorded.fragments.origins d.slab.geometry.roofSite).trans
    (Second.marked_forward (rows.imp d.headers))
  have both : write = Second.marked d.τ d.zs.reverse ∪ Second.marked d.τ edit := by
    simp only [write,Second.marked,List.flatMap_append,List.filterMap_append,List.toFinset_append]
  rw [both]
  exact ⟨paid ticket rfl (by rw [Bool.not_not]) (forward.trans Finset.subset_union_left) old,
    paid ticket rfl rfl ((reverse_marked forest).trans Finset.subset_union_right) old⟩

end Replay

end DCH.Unified.Merger.TwoPhaseEngine
