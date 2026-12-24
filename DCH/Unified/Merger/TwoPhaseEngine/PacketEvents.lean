module
public import DCH.Unified.Merger.TwoPhaseEngine.StackVolume
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.TwoPhaseEngine
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open TieBookWrapper (Heap Row Split)
open PerturbCmp Overlay MergerBands CertRefine ColumnRay
open scoped Classical


open Fusion ArchiveWindow Historical PhysMergerStep
namespace Second
variable {S T U : Finset Point} {H K : Finset Shortcut} {tab : CandidateTable T}
  {W : EdgeWindows T U} {blocks : List (HeldSegment S K tab)}
  {ys edit : List SiteData} {es : List (PhaseEvent T S K)} {τ : Params} {b : Bool}
  {r : ℕ} {I J : Inputs} {G L : Finset Point} {flip : Bool} {p : Point} {xs : List Point}
  {f : Heap} {scan : StageSource r I J L G b flip p xs f}

theorem packet_of_slab (a : Slab τ scan)
    {raw : List (SiteBand ((painted τ J G).side (!b)).toFinset
      ((painted τ J G).side b).toFinset (scan.x.family τ b))} (d : Repaired raw)
    (disc : d.U = discretize ((painted τ J G).side b).toFinset (scan.x.family τ b))
    (lo : d.lo = a.w.faces.p.point.1) (hi : d.hi = a.w.faces.q.point.1) : d.Packet xs.length := by
  have fr := a.fr
  refine ⟨disc,a.view,_,_,_,fr.edit,fr.left,fr.right,?_,?_,?_⟩
  · rw [a.fresh];simp [packet]
  · rw [lo,hi];exact Sites.choice_wings a.w.faces.part fr.left fr.right fr.first fr.last
  rw [lo,hi]
  exact fun _ m => span_between (endpoint_mem a.w.faces.p) (endpoint_mem a.w.faces.q) m

private def sizeOfJob (j : Refine.Job T S K) :=
  openColumns (UpperChain T) j.a.point.1 j.d.point.1

private theorem event_count {js : List (Refine.Job T S K)}
    (trace : Refine.Forest W τ js edit es) :
    es.length ≤ (js.map sizeOfJob).sum := by
  induction trace with
  | nil => exact le_rfl
  | @cons j js vs zs cells log rest good run _ _ ih =>
    have events := (run.events good.2.1).1
    have order : (log.map fun e => e.pivot.p).Pairwise (fun x y => x.1 < y.1) :=
      List.pairwise_map.mpr events.pivots
    rw [List.length_append,List.map_cons,List.sum_cons,Nat.add_comm]
    refine Nat.add_le_add ?_ ih
    rw [sizeOfJob,openColumns,List.countP_eq_length_filter,
      ←List.length_map (f:=fun e : PhaseEvent T S K => e.pivot.p)]
    apply SpliceView.list_size (order.imp (fun h eq => h.ne (congrArg Prod.fst eq)))
    intro z m
    obtain ⟨e,h,rfl⟩ := List.mem_map.mp m
    exact List.mem_filter.mpr ⟨mem_upperChain.mpr e.pivot.ray.vertex,decide_eq_true (events.interior _ h)⟩

theorem reverse_events (models : blocks.Forall₂ (CandidateModels b τ) ys)
    (trace : Refine.Forest W τ (jobs blocks ys) edit es) :
    es.length ≤ (ys.map fun z => z.inner.length).sum := by
  apply (event_count trace).trans_eq
  rw [jobs,List.map_reverse,List.sum_reverse]
  clear trace
  induction models with
  | nil => rfl
  | cons h _ ih =>
    rw [List.zipWith_cons_cons,List.map_cons,List.sum_cons,ih,List.map_cons,List.sum_cons,candidate_length h]
    rfl

end Second

end DCH.Unified.Merger.TwoPhaseEngine
