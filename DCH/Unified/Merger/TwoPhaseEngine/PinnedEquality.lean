module
public import DCH.Unified.Merger.TwoPhaseEngine.PinnedIntervals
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
  {scan : ReachableScan D r I J K G u b flip p xs f s}


open Direct Set
namespace PinnedLane
variable {x : Data} {h : Heap} {b : Bool} {τ : Params} {S T : Finset Point}
    {D : Finset Shortcut} {e f : EdgeEquality T S D} {u v : Loc}

private theorem order (chain : ChainAt (x.lane b) τ T) :
    (x.lane b).Pairwise (fun a d => (a.eval τ).1 < (d.eval τ).1) := by
  have ord := upperChain_increasing T
  rw [← chain.order,List.pairwise_map] at ord
  exact ord

private theorem vertex (chain : ChainAt (x.lane b) τ T) (a : Loc) (m : a ∈ x.lane b) :
    a.eval τ ∈ upperVertices T := by
  rw [← mem_upperChain,← chain.order]
  exact List.mem_map_of_mem m

theorem equality_interval (live : PinnedLane x h b) (chain : ChainAt (x.lane b) τ T)
    (left : u.eval τ = e.r) (right : v.eval τ = f.l)
    (lo : u ∈ x.lane b) (hi : v ∈ x.lane b) (width : e.point.1 ≤ f.point.1) :
    ∃ row, ∃ vs : List Loc, h.lookup u.addr = some row ∧
      Candidate.Segment h (row 3) (.ptr v.addr) vs.reverse ∧
      vs.map (Loc.eval τ) = closedPart (UpperChain T) e.point.1 f.point.1 ∧
      vs.Sublist (x.lane b) := by
  obtain ⟨pre,rest,a⟩ := List.append_of_mem lo
  obtain ⟨before,post,c⟩ := List.append_of_mem hi
  obtain ⟨row,lk,_,_,prev,_⟩ := live.links _ _ _ a
  have ha := order chain
  have hc := ha
  rw [a,List.pairwise_append] at ha
  rw [c,List.pairwise_append] at hc
  have below (d) (m : d ∈ pre) : (d.eval τ).1 < e.point.1 := by
    have lt := ha.2.2 d m u List.mem_cons_self
    rw [left] at lt
    by_contra! ge
    exact lt.not_ge (e.edge.2.2.2 _ (vertex chain d (by simp [a,m])) (e.column.1.trans_le ge))
  have above (d) (m : d ∈ post) : f.point.1 < (d.eval τ).1 := by
    have lt := (List.pairwise_cons.mp hc.2.1).1 d m
    rw [right] at lt
    exact f.column.2.trans_le (f.edge.2.2.2 _ (vertex chain d (by simp [c,m])) lt)
  have after (d) (m : d ∈ u::rest) : e.point.1 < (d.eval τ).1 := by
    rcases List.mem_cons.mp m with rfl|m
    · rw [left];exact e.column.2
    exact e.column.2.trans (by rw [← left];exact (List.pairwise_cons.mp ha.2.1).1 d m)
  have prior (d) (m : d ∈ before ++ [v]) : (d.eval τ).1 < f.point.1 := by
    rcases List.mem_append.mp m with m|m
    · exact lt_trans (hc.2.2 d m v List.mem_cons_self) (by rw [right];exact f.column.1)
    rw [List.mem_singleton.mp m,right];exact f.column.1
  have split : pre ++ u::rest = (before ++ [v]) ++ post := by simpa only
    [List.append_assoc,List.singleton_append] using a.symm.trans c
  obtain ⟨vs,eq,tail⟩ : ∃ vs, before ++ [v] = pre ++ vs ∧ u::rest = vs ++ post := by
    rcases List.append_eq_append_iff.mp split with ok|⟨ws,eq,tail⟩
    · exact ok
    cases ws with
    | nil => exact ⟨[],by simpa using eq.symm,by simpa using tail.symm⟩
    | cons d ds =>
      have p := below d (by rw [eq];simp)
      have q := above d (by rw [tail];simp)
      exact (p.not_ge (width.trans q.le)).elim
  have lane : x.lane b = pre ++ vs ++ post := by rw [a,tail,List.append_assoc]
  have last_ : last (pre ++ vs) = .ptr v.addr := by
    rw [← eq];simp [last,List.getLast?_append,DCH.Unified.JoinDelete.optPtr]
  have path := (live.backward lane).2
  rw [last_,← prev] at path
  refine ⟨row,vs,lk,path,?_,by rw [lane]; exact
    (List.sublist_append_right ..).trans (List.sublist_append_left ..)⟩
  rw [closedPart,← chain.order,lane,List.map_append,List.map_append,List.filter_append,List.filter_append]
  have l : closedPart (pre.map (Loc.eval τ)) e.point.1 f.point.1 = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro d m
    obtain ⟨d,md,rfl⟩ := List.mem_map.mp m
    simp [(below d md).not_ge]
  have r : closedPart (post.map (Loc.eval τ)) e.point.1 f.point.1 = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro d m
    obtain ⟨d,md,rfl⟩ := List.mem_map.mp m
    simp [(above d md).not_ge]
  have mid : closedPart (vs.map (Loc.eval τ)) e.point.1 f.point.1 = vs.map (Loc.eval τ) := by
    apply List.filter_eq_self.mpr
    intro d m
    obtain ⟨d,md,rfl⟩ := List.mem_map.mp m
    exact decide_eq_true ⟨(after d (by rw [tail];simp [md])).le,(prior d (by rw [eq];simp [md])).le⟩
  unfold closedPart at l r mid
  rw [l,r,mid,List.nil_append,List.append_nil]


end PinnedLane

end DCH.Unified.Merger.TwoPhaseEngine
