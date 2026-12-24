module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.SweepCertificates
public import DCH.Unified.Merger.PhysMergerFinal.Border.Positions
public import DCH.Unified.Merger.PhysMergerFinal.Reverse.Index.Interval
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Finish
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreBack DisjointCoreFront DisjointCoreWindow PerturbCmp Filter
open SpineCore SpineBack MergerBands
open DCH.JoinDelete.Physical (Directory)
open TieBookWrapper (Heap Name Split volume values delivered)
open scoped Classical
open Start.Launch (StageWidth Report Register Refreshed)
set_option maxRecDepth 4096
set_option maxHeartbeats 800000
open TwoPhaseEngine DisjointCoreTwoPhase
open Refine Overlay CertRefine PhysMergerStep
open Exchange Historical
namespace ArchiveNames
variable {x : Data} {b : Bool} {τ : Params} {S T : Finset Point}
  {H : Finset Shortcut} {tab : CandidateTable S} {r : Exchange.Record tab T H}
  {z : SiteData} {u v : Loc} {l : Line} {e : BoundRec} {vs : List Loc}

private theorem order (chain : ChainAt (x.lane b) τ T) :
    (x.lane b).Pairwise (fun a d => (a.eval τ).1 < (d.eval τ).1) := by
  have ord := upperChain_increasing T
  rw [← chain.order,List.pairwise_map] at ord
  exact ord

private theorem vertex (chain : ChainAt (x.lane b) τ T) (a : Loc) (m : a ∈ x.lane b) :
    a.eval τ ∈ upperVertices T := by
  rw [← mem_upperChain,← chain.order]
  exact List.mem_map_of_mem m

theorem interval (chain : ChainAt (x.lane b) τ S)
    (lo : u ∈ x.lane b) (hi : v ∈ x.lane b)
    (left : ∀ p ∈ upperVertices S, r.lo.point.1 ≤ p.1 ↔ (u.eval τ).1 ≤ p.1)
    (right : ∀ p ∈ upperVertices S, p.1 ≤ r.hi.point.1 ↔ p.1 ≤ (v.eval τ).1)
    (mem : vs ⊆ x.lane b)
    (eq : vs.map (Loc.eval τ) = closedPart (UpperChain S) r.lo.point.1 r.hi.point.1) :
    ∃ xs ys, x.lane b = xs ++ vs ++ ys ∧ (vs ++ ys).head? = some u ∧
      (xs ++ vs).getLast? = some v := by
  obtain ⟨pre,rest,a⟩ := List.append_of_mem lo
  obtain ⟨before,post,c⟩ := List.append_of_mem hi
  have ha := order chain
  have hc := ha
  rw [a,List.pairwise_append] at ha
  rw [c,List.pairwise_append] at hc
  have width := r.handle.order.1.le
  have below (d) (m : d ∈ pre) : (d.eval τ).1 < r.lo.point.1 :=
    lt_of_not_ge fun ge => (ha.2.2 d m u List.mem_cons_self).not_ge
      ((left _ (vertex chain d (by simp [a,m]))).mp ge)
  have above (d) (m : d ∈ post) : r.hi.point.1 < (d.eval τ).1 :=
    lt_of_not_ge fun ge => ((List.pairwise_cons.mp hc.2.1).1 d m).not_ge
      ((right _ (vertex chain d (by simp [c,m]))).mp ge)
  have after (d) (m : d ∈ u::rest) : r.lo.point.1 ≤ (d.eval τ).1 := by
    apply (left _ (vertex chain d (by rw [a];exact List.mem_append_right _ m))).mpr
    rcases List.mem_cons.mp m with rfl|m
    · exact le_rfl
    exact ((List.pairwise_cons.mp ha.2.1).1 d m).le
  have prior (d) (m : d ∈ before ++ [v]) : (d.eval τ).1 ≤ r.hi.point.1 := by
    apply (right _ (vertex chain d (by rw [c];simp at m ⊢;tauto))).mpr
    rcases List.mem_append.mp m with m|m
    · exact (hc.2.2 d m v List.mem_cons_self).le
    rw [List.mem_singleton.mp m]
  have split : pre ++ u::rest = (before ++ [v]) ++ post := by simpa only
    [List.append_assoc,List.singleton_append] using a.symm.trans c
  obtain ⟨ws,join,tail⟩ : ∃ ws, before ++ [v] = pre ++ ws ∧ u::rest = ws ++ post := by
    rcases List.append_eq_append_iff.mp split with ok|⟨ws,eq,tail⟩
    · exact ok
    cases ws with
    | nil => exact ⟨[],by simpa using eq.symm,by simpa using tail.symm⟩
    | cons d ds =>
      have p := below d (by rw [eq];simp)
      have q := above d (by rw [tail];simp)
      exact (p.not_ge (width.trans q.le)).elim
  have lane : x.lane b = pre ++ ws ++ post := by rw [a,tail,List.append_assoc]

  suffices vs = ws by rw [this]; exact ⟨_,_,lane,by rw [←tail];rfl,by rw [←join];simp⟩
  refine Start.Reverse.Index.same_list chain mem (by rw [lane];intro q m; simp [m]) (eq.trans ?_)
  symm
  rw [closedPart,← chain.order,lane,List.map_append,List.map_append,List.filter_append,List.filter_append]
  have l : closedPart (pre.map (Loc.eval τ)) r.lo.point.1 r.hi.point.1 = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro d m
    obtain ⟨d,md,rfl⟩ := List.mem_map.mp m
    simp [(below d md).not_ge]
  have empty : closedPart (post.map (Loc.eval τ)) r.lo.point.1 r.hi.point.1 = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro d m
    obtain ⟨d,md,rfl⟩ := List.mem_map.mp m
    simp [(above d md).not_ge]
  have mid : closedPart (ws.map (Loc.eval τ)) r.lo.point.1 r.hi.point.1 = ws.map (Loc.eval τ) := by
    apply List.filter_eq_self.mpr
    intro d m
    obtain ⟨d,md,rfl⟩ := List.mem_map.mp m
    exact decide_eq_true ⟨(after d (by rw [tail];simp [md])),(prior d (by rw [join];simp [md]))⟩
  unfold closedPart at l empty mid
  rw [l,empty,mid,List.nil_append,List.append_nil]

theorem span (chain : ChainAt (x.lane b) τ S) (row : History.Corresponds τ r z)
    (src : Referenced x b z) : DisjointCoreCreate.Log.Slice x b z := by
  have atEnd {e : BoundRec} (a : EndAt x b e) : e.vertex ∈ x.lane b :=
    a.elim (fun m => m.1) (fun m => m.2.1.1)
  exact interval (r:=r) chain (atEnd src.lo) (atEnd src.hi)
    (fun _ m => Border.low_test m row.low) (fun _ m => Border.high_test m row.high)
    src.span.subset row.points

end ArchiveNames

end DCH.Unified.Merger.PhysMergerFinal.Finish
