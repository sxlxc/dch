module
public import DCH.Unified.Merger.PhysMergerFinal.Cost.MatchLinks
import Mathlib.Tactic

/-! A clipped symbolic lane coincides with the corresponding mathematical search chain down to its boundary index. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Cost
open PointerMachine HeapFrame DCH.Merger DCH.Merger.Physical.BridgeCode
open DisjointCore DisjointCoreFront PerturbCmp Filter
open BypassTable Overlay Set
open TieBookWrapper (Heap Row)
open GuardWindowBridge Schedule
open Start.Bridge (ask align vals piece)
open PointerBridgeSearch (Links)
open SymbolicBridgeSearch (symBridgeLoop symBridgeLoop_agrees)
open MergerReplace.Search (model)
open scoped Classical
set_option maxRecDepth 4096
set_option maxHeartbeats 800000
variable {τ : Params} {bank bank' : List Saved} {vs ws L R : List Loc} {a c : Links}
  {S T : Finset Point} {A : Inputs} {base : Heap} {pool : Finset Point} {d : Bool}
  {item : Event} {answer : SearchResult} {p q u v : Loc}

structure Projects (τ : Params) (vs : List Loc) {S : Finset Point} (C : SearchChain S) : Prop where
  range : S = (vals vs τ).toFinset
  length : C.length = vs.length
  point : ∀ i (hi : i < vs.length), (C.node i).point = vs[i].eval τ
  matchesAt : (model (vs.map Loc.point)).MatchesAt τ C
  contains : ∀ x ∈ S, x ∈ upperVertices S

theorem projects {xs : List Point} (t : BaseChain xs.toFinset xs)
    (eq : xs = vals vs τ) : Projects τ vs t.search := by
  subst xs
  refine ⟨rfl,List.length_map _,?_,align t,?_⟩
  · intro i hi
    simp [BaseChain.search,links,vals,hi]
  exact fun x hx => (t.vertices _).mp ((t.inputs _).mpr hx)

theorem left_cut (chain : ChainAt vs τ S) (nd : (vs.map Loc.node).Nodup)
    (mp : p ∈ vs) (left : Start.Bridge.Left vs L p.node) :
    Projects τ L (chainL S (p.eval τ)) ∧
      ((chainL S (p.eval τ)).node ((chainL S (p.eval τ)).length-1)).point = p.eval τ := by
  obtain ⟨i,rd,rfl⟩ := left.spec
  obtain ⟨len,eq⟩ := List.getElem?_eq_some_iff.mp rd
  rw [List.getElem_map] at eq
  have hi : i < vs.length := by simpa using len
  have e := List.inj_on_of_nodup_map nd (List.getElem_mem hi) mp eq
  subst p
  have le : ∀ v ∈ vs.take (i+1), (v.eval τ).1 ≤ (vs[i].eval τ).1 := by
    intro v mv
    obtain ⟨j,hj,rfl⟩ := List.mem_iff_getElem.mp mv
    rw [List.getElem_take]
    rw [List.length_take] at hj
    rcases (show j ≤ i by omega).eq_or_lt with rfl|lt
    · exact le_rfl
    exact (chain.lt (by omega) hi (by omega)).le
  have gt : ∀ v ∈ vs.drop (i+1), (vs[i].eval τ).1 < (v.eval τ).1 := by
    intro v mv
    obtain ⟨j,hj,rfl⟩ := List.mem_iff_getElem.mp mv
    rw [List.getElem_drop]
    rw [List.length_drop] at hj
    exact chain.lt hi (by omega) (by omega)
  have cut : cutL S (vs[i].eval τ) = vals (vs.take (i+1)) τ := by
    have parts : UpperChain S = vals (vs.take (i+1)) τ ++ vals (vs.drop (i+1)) τ := by
      rw [vals,vals,←List.map_append,List.take_append_drop,chain.order]
    unfold cutL cutVertices
    rw [parts,List.filter_append,List.filter_eq_self.mpr ?_,List.filter_eq_nil_iff.mpr ?_,
      List.append_nil]
    swap
    · intro v m
      obtain ⟨w,mw,rfl⟩ := List.mem_map.mp m
      exact decide_eq_true (le w mw)
    intro v m h
    obtain ⟨w,mw,rfl⟩ := List.mem_map.mp m
    exact (gt w mw).not_ge (of_decide_eq_true h)
  have pr := projects (cut_chain S _) cut
  have length : (vs.take (i+1)).length = i+1 := by rw [List.length_take];omega
  refine ⟨pr,?_⟩
  unfold chainL
  rw [pr.length,length,Nat.add_sub_cancel,pr.point _ (by omega),List.getElem_take]

theorem right_cut (chain : ChainAt ws τ T) (nd : (ws.map Loc.node).Nodup)
    (mq : q ∈ ws) (right : Start.Bridge.Right ws R q.node) :
    Projects τ R (chainR T (q.eval τ)) ∧
      ((chainR T (q.eval τ)).node 0).point = q.eval τ := by
  obtain ⟨i,rd,rfl⟩ := right.spec
  obtain ⟨len,eq⟩ := List.getElem?_eq_some_iff.mp rd
  rw [List.getElem_map] at eq
  have hi : i < ws.length := by simpa using len
  have e := List.inj_on_of_nodup_map nd (List.getElem_mem hi) mq eq
  subst q
  have lt : ∀ v ∈ ws.take i, (v.eval τ).1 < (ws[i].eval τ).1 := by
    intro v mv
    obtain ⟨j,hj,rfl⟩ := List.mem_iff_getElem.mp mv
    rw [List.getElem_take]
    rw [List.length_take] at hj
    exact chain.lt (by omega) hi (by omega)
  have ge : ∀ v ∈ ws.drop i, (ws[i].eval τ).1 ≤ (v.eval τ).1 := by
    intro v mv
    obtain ⟨j,hj,rfl⟩ := List.mem_iff_getElem.mp mv
    rw [List.getElem_drop]
    rw [List.length_drop] at hj
    cases j
    · exact le_rfl
    exact (chain.lt hi (by omega) (by omega)).le
  have cut : cutR T (ws[i].eval τ) = vals (ws.drop i) τ := by
    have parts : UpperChain T = vals (ws.take i) τ ++ vals (ws.drop i) τ := by
      rw [vals,vals,←List.map_append,List.take_append_drop,chain.order]
    unfold cutR cutVertices
    rw [parts,List.filter_append,List.filter_eq_nil_iff.mpr ?_,List.filter_eq_self.mpr ?_,
      List.nil_append]
    swap
    · intro v m h
      obtain ⟨w,mw,rfl⟩ := List.mem_map.mp m
      exact (lt w mw).not_ge (of_decide_eq_true h)
    intro v m
    obtain ⟨w,mw,rfl⟩ := List.mem_map.mp m
    exact decide_eq_true (ge w mw)
  have pr := projects (cut_chain T _) cut
  refine ⟨pr,?_⟩
  unfold chainR
  rw [pr.point _ (by rw [List.length_drop];omega),List.getElem_drop]
  simp

end DCH.Unified.Merger.PhysMergerFinal.Cost
