module
public import DCH.Unified.Merger.PhysMergerFinal.Cost.Path
public import DCH.Unified.Merger.PhysMergerFinal.Ticket.Solved
import Mathlib.Tactic

/-! Only the bypass entries read at live search positions can affect the execution trace. -/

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

def On (τ : Params) (bank : List Saved) (vs : List Loc) (links : Links) :=
  ∀ i (hi : i < vs.length) (dir : Bool) (j : ℕ), links i dir = some j ↔
    ∃ hj : j < vs.length, (vs[i].eval τ,vs[j].eval τ) ∈ savedPairs bank ∧
      (if dir then i < j else j < i)

theorem On.lookup_eq (on_ : On τ bank vs a)
    (C : SearchChain S) (len : C.length = vs.length)
    (point : ∀ i (hi : i < vs.length), (C.node i).point = vs[i].eval τ)
    (i : ℕ) (hi : i < C.length) (dir : Bool) :
    a i dir = lookup (restrictPairs C (savedPairs bank)) i dir := by
  have lt : i < vs.length := by omega
  unfold lookup
  by_cases h : ∃ j, (i,j) ∈ restrictPairs C (savedPairs bank) ∧ (if dir then i < j else j < i)
  · rw [dite_eq_left h]
    obtain ⟨mem,way⟩ := h.choose_spec
    obtain ⟨_,hj,m⟩ := (mem_restrictPairs C).mp mem
    have j : h.choose < vs.length := by omega
    rw [point i lt,point h.choose j] at m
    exact (on_ i lt dir _).mpr ⟨j,m,way⟩
  · rw [dite_eq_right h]
    cases e : a i dir with
    | none => rfl
    | some j =>
      obtain ⟨hj,m,way⟩ := (on_ i lt dir j).mp e
      apply False.elim
      apply h
      refine ⟨j,(mem_restrictPairs C).mpr ⟨hi,by omega,?_⟩,way⟩
      rw [point i lt,point j hj]
      exact m

theorem plan_loop {X : SearchChain S} {Y : SearchChain T} {z : ℝ}
    (w : Plan X Y z) {jump actual : Bypasses}
    (left : ∀ i, i < X.length → ∀ d, jump false i d = actual false i d)
    (right : ∀ i, i < Y.length → ∀ d, jump true i d = actual true i d)
    (fuel : ℕ) (st : SearchPosition) (ok : st.Valid X.length Y.length w.gi w.gj) :
    bridgeLoop X Y z jump fuel st = bridgeLoop X Y z actual fuel st := by
  induction fuel generalizing st with
  | zero => rfl
  | succ fuel ih =>
    unfold bridgeLoop
    cases hm : (DCH.Merger.direction (X.node st.left.atIndex)
        (Y.node st.right.atIndex) z).step with
    | none => rfl
    | some pair =>
      obtain ⟨side,forward⟩ := pair
      have go := search_step_towards X Y w.left w.right w.goal ok hm
      have valid := (st.move_spec ok side forward jump go).1
      have same : st.move side forward jump = st.move side forward actual := by
        cases side
        · simp [SearchPosition.move,left _ (ok.1.2.trans_le ok.2.2.1)]
        simp [SearchPosition.move,right _ (ok.2.2.2.1.2.trans_le ok.2.2.2.2.2)]
      dsimp only
      rw [ih _ valid,same]

end DCH.Unified.Merger.PhysMergerFinal.Cost
