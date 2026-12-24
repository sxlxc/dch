module
public import DCH.Unified.Merger.TwoPhaseEngine.AccessFrame
public import DCH.Unified.Merger.TwoPhaseEngine.PinnedLane
public import DCH.Unified.Merger.TwoPhaseEngine.PinnedJobs
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.TwoPhaseEngine
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open TieBookWrapper (Heap)
open PerturbCmp Overlay CertRefine Fusion Direct
open scoped Classical

variable {x : Data} {b : Bool} {h : Heap} {lane : List Loc} {v : Loc}
  {S T : Finset Point} {H : Finset Shortcut} {tab : CandidateTable T}
  {block : HeldSegment S H tab} {z : SiteData} {τ : Params}

theorem PinnedLane.faces (pin : PinnedLane x h b)
    (cache : ∀ a ∈ x.lane b, Access.Cache h a) :
    ∀ {v n p}, ShadowNeighbors (x.lane b) v n p →
      Access.Facing h false v n ∧ Access.Facing h true v p := by
  rintro _ _ _ ⟨i,hi,rfl,rfl,rfl⟩
  have eq : x.lane b = (x.lane b).take i ++ (x.lane b)[i] :: (x.lane b).drop (i+1) := by
    rw [← List.drop_eq_getElem_cons hi,List.take_append_drop]
  obtain ⟨r,lk,n,_,p,_⟩ := pin.links _ _ _ eq
  have more (w : Loc) (hw : w ∈ x.lane b) :
      Access.Cache h w ∧ ∃ row, h.lookup w.addr = some row ∧ row 2 = .ptr w.cache := by
    obtain ⟨_,_,e⟩ := List.append_of_mem hw
    obtain ⟨_,rd,_,ptr,_⟩ := pin.links _ _ _ e
    exact ⟨cache w hw,_,rd,ptr⟩
  have c := cache _ (List.getElem_mem hi)
  refine ⟨⟨c,⟨r,lk,?_⟩,?_⟩,c,⟨r,lk,?_⟩,?_⟩
  · simpa [first,front,List.head?_drop] using n
  · exact fun w hw => more w (List.mem_of_getElem? hw)
  · rw [last,List.getLast?_map] at p;exact p
  exact fun w hw => more w (List.mem_of_mem_take (List.mem_of_getLast? hw))

theorem PinnedLane.equality_reads (pin : PinnedLane x h b)
    (cache : ∀ a ∈ x.lane b, Access.Cache h a)
    (model : CandidateModels (!b) τ block z) : Access.Reads h (x.lane b) z := by
  refine ⟨pin.faces cache,?_⟩
  have lo : z.lo.kind = .equality := model.1.1
  have hi : z.hi.kind = .equality := model.2.1.1
  simp [facingLine,lo,hi]

theorem Second.candidate_neighbors (chain : lane.map (Loc.eval τ) = UpperChain T)
    (model : CandidateModels (!b) τ block z) (sub : z.inner.Sublist lane)
    (m : v ∈ z.inner) : ∃ i j, ShadowNeighbors lane v (some i) (some j) := by
  have mid := List.mem_map_of_mem (f:=Loc.eval τ) m
  rw [model.2.2.1,closedPart,List.mem_filter,decide_eq_true_eq] at mid
  have l : block.a.l ∈ lane.map (Loc.eval τ) := by rw [chain,mem_upperChain];exact block.a.edge.1
  have r : block.b.r ∈ lane.map (Loc.eval τ) := by rw [chain,mem_upperChain];exact block.b.edge.2.1
  obtain ⟨a,ma,ea⟩ := List.mem_map.mp l
  obtain ⟨d,md,ed⟩ := List.mem_map.mp r
  have left : (a.eval τ).1 < (v.eval τ).1 := by rw [ea];exact block.a.column.1.trans_le mid.2.1
  have right : (v.eval τ).1 < (d.eval τ).1 := by rw [ed];exact mid.2.2.trans_lt block.b.column.2
  have order := upperChain_increasing T
  rw [← chain,List.pairwise_map] at order
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp (sub.subset m)
  obtain ⟨j,hj,rfl⟩ := List.mem_iff_getElem.mp ma
  obtain ⟨k,hk,rfl⟩ := List.mem_iff_getElem.mp md
  have low : j < i := by
    rcases lt_trichotomy i j with lt|rfl|gt
    · exact (left.asymm (List.pairwise_iff_getElem.mp order i j hi hj lt)).elim
    · exact (lt_irrefl _ left).elim
    exact gt
  have high : i < k := by
    rcases lt_trichotomy k i with lt|rfl|gt
    · exact (right.asymm (List.pairwise_iff_getElem.mp order k i hk hi lt)).elim
    · exact (lt_irrefl _ right).elim
    exact gt
  refine ⟨lane[i+1]'(by omega),lane[i-1]'(by omega),i,hi,rfl,List.getElem?_eq_getElem _,?_⟩
  rw [List.getLast?_eq_getElem?,List.length_take,min_eq_left hi.le,List.getElem?_take_of_lt (by omega)]
  exact List.getElem?_eq_getElem _

end DCH.Unified.Merger.TwoPhaseEngine
