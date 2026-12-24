module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.CodecBuried
import Mathlib.Tactic

/-! A replacement between two points above the same shortcut stays strictly
above it. In particular no predicate on the shortcut line is needed. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Finish.Codec
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreCreate DisjointCoreWindow SpineCore
open TieBookWrapper (Heap Row Split Mem Code Micro Name)
open FingerTree24Mut (Step)
open PerturbCmp Filter
open scoped Classical
set_option maxRecDepth 4096
set_option maxHeartbeats 800000
variable {h g f : Heap} {root i j : ℕ} {d : Bool} {l r v : Loc} {vs : List Loc}
  {s : Mem} {c : Cut} {x : Data} {pre tail xs ys : List Loc} {row : Row}
  {I : Inputs} {K : Finset Point} {u : Name} {enc : Bool}

open DisjointCoreFront SpineFront CutList
variable {b flip : Bool} {a : Anchors} {J : Inputs} {G : Finset Point}
  {lo hi : Loc} {pkt : List Point} {y : Data} {τ : Params}

theorem Buried.fresh (buried : Buried lo a.pivot hi)
    (lay : HistoricalLayout x root I K u h)
    (model : Forecast x y I J K G b flip a lo hi pkt vs) (ok : J.Legal) :
    ∀ v ∈ vs, v.shortcut = a.pivot.shortcut := by
  obtain ⟨_,_,_,live,_⟩ := lay.physical
  obtain ⟨pre,tail,prior,next⟩ := model.span
  obtain ⟨i,key⟩ := Option.isSome_iff_exists.mp (Option.isSome_iff_ne_none.mpr buried.marked)
  have mp : a.pivot ∈ x.lane b := by simp [prior]
  have old := live.graph.shortcut _ (inAll mp) i key
  rw [lane_side live.graph mp] at old
  obtain ⟨c,mc,rfl⟩ := List.mem_map.mp old
  obtain ⟨z,mz,addr,_⟩ := buried.cut model mc
  obtain ⟨τ,spec,pad⟩ := (model.exact.and (TieBookWrapper.padded ok G)).exists
  obtain ⟨geo,src,own⟩ := spec b
  obtain ⟨k,ev,lower⟩ := (geo.owners lo (by simp [prior]) z mz).mp
    (buried.left.trans (key.trans (congrArg some addr.symm)))
  obtain ⟨w,test,upper⟩ := (geo.owners hi (by simp [prior]) z mz).mp
    (buried.right.trans (key.trans (congrArg some addr.symm)))
  obtain rfl := Option.some.inj (ev.symm.trans test)
  have chain := src.trans (pad.legal.side_canonical b)
  have vert (v) (n : v ∈ y.lane b) :
      v.eval τ ∈ upperVertices ((painted τ J G).side b).toFinset := by
    rw [←mem_upperChain,←chain];exact List.mem_map_of_mem n
  have ord : (y.lane b).Pairwise (fun p q => (p.eval τ).1 < (q.eval τ).1) := by
    have sorted := upperChain_increasing ((painted τ J G).side b).toFinset
    rw [←chain] at sorted
    have pairs := List.pairwise_map.mp sorted
    exact pairs
  rw [next,List.pairwise_append,List.pairwise_append] at ord
  intro v mv
  have mem : v ∈ y.lane b := by simp [next,mv]
  rw [key,←addr]
  apply (own _ mem z mz).mpr
  exact ⟨k,ev,SpliceView.above_intermediate k
    (ord.1.2.2 lo (by simp) v mv)
    (ord.2.2 v (List.mem_append_right _ mv) hi List.mem_cons_self)
    (vert lo (by simp [next])).1 (vert hi (by simp [next])).1 (vert v mem) lower.le upper.le⟩

theorem Buried.deep (buried : Buried lo a.pivot hi)
    (lay : HistoricalLayout x root I K u h)
    (model : Forecast x y I J K G b flip a lo hi pkt vs) (ok : J.Legal) :
    ∀ v ∈ vs, Deep y v.addr := by
  have fresh := buried.fresh lay model ok
  obtain ⟨pre,tail,_,next⟩ := model.span
  intro v mv
  obtain ⟨xs,ys,eq⟩ := List.append_of_mem mv
  have all (w) (m : w ∈ lo::vs ++ [hi]) : w.shortcut = a.pivot.shortcut := by
    rcases List.mem_append.mp m with m|m
    · rcases List.mem_cons.mp m with rfl|m
      · exact buried.left
      exact fresh _ m
    rw [List.mem_singleton.mp m,buried.right]
  have left : ∃ ps l, (pre++[lo])++xs = ps++[l] ∧ l.shortcut = a.pivot.shortcut := by
    cases xs using List.reverseRecOn with
    | nil => exact ⟨pre,lo,by simp,all _ (by simp)⟩
    | append_singleton xs l =>
      exact ⟨(pre++[lo])++xs,l,by simp,all _ (by simp [eq])⟩
  have right : ∃ r rest, ys ++ hi :: tail = r::rest ∧ r.shortcut = a.pivot.shortcut := by
    cases ys with
    | nil => exact ⟨hi,tail,rfl,all _ (by simp)⟩
    | cons r ys => exact ⟨r,ys++hi::tail,rfl,all _ (by simp [eq])⟩
  obtain ⟨ps,l,e,left⟩ := left
  obtain ⟨r,qs,f,right⟩ := right
  refine ⟨b,ps,l,v,r,qs,?_,rfl,?_⟩
  swap
  · simp [left,right,fresh v mv,buried.marked]
  rw [next,eq,List.append_assoc (pre++[lo]),List.append_assoc xs,List.cons_append,
    ←List.append_assoc (pre++[lo]),e,f]
  simp

end DCH.Unified.Merger.PhysMergerFinal.Finish.Codec
