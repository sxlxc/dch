module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.CodecInstall
public import DCH.Unified.Merger.PhysMergerFinal.Finish.Available
import Mathlib.Tactic

/-! The crossing replacements do not alter selected vertices or splitter reserve. Only inserted points can increase the column potential. -/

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
open DCH.Merger.Physical.BridgeCode DCH.Merger.Physical
open Historical MergerCharges MergerReplace CertRefine
open DisjointCoreBack
variable {b : Bool} {J : Inputs} {G : Finset Point} {pkt : List Point}
  {y : Data} {τ : Params} {p : Point} {ll rr : Option Refit} {stream : List Loc}
  {α β ρ k₁ k₂ : ℕ}


theorem candidate_marks :
    marks τ (candidate x y ll rr stream) = marks τ x := by
  rw [marks,marks,Data.both,Data.both,List.filter_append,List.filter_append]
  exact congrArg _ (congrArg₂ List.append (revise_ordinary ..) (revise_ordinary ..))

theorem candidate_reserve :
    (candidate x y ll rr stream).reserve = x.reserve := by
  have same (d) : archiveReserve ((candidate x y ll rr stream).archive d) =
      archiveReserve (x.archive d) := by
    change (((x.archive d).map (revise ll rr)).map siteReserve).sum = _
    rw [List.map_map];rfl
  exact congrArg₂ Nat.add (same false) (same true)

private theorem column_side (edit : LegalReplace I b p pkt) (d : Bool) :
    (∑ q ∈ ((I.replace b p pkt).side d).toFinset,
      ownerCredit (I.replace b p pkt) d ∅ 0 q) ≤
    (∑ q ∈ (I.side d).toFinset, ownerCredit I d ∅ 0 q) + 3*pkt.length := by
  let J := I.replace b p pkt
  let U := (I.side d).toFinset ∪ (J.side d).toFinset ∪ pkt.toFinset
  have onU {A : Inputs} (sub : (A.side d).toFinset ⊆ U) :
      ∑ q ∈ U, ownerCredit A d ∅ 0 q =
        ∑ q ∈ (A.side d).toFinset, ownerCredit A d ∅ 0 q := by
    symm
    apply Finset.sum_subset sub
    intro q _ out
    simp [ownerCredit,DCH.Merger.phase,out,Phase.credit]
  have before : (I.side d).toFinset ⊆ U :=
    Finset.subset_union_left.trans Finset.subset_union_left
  have after : (J.side d).toFinset ⊆ U :=
    Finset.subset_union_right.trans Finset.subset_union_left
  have one (q : Point) (_ : q ∈ U) :
      ownerCredit J d ∅ 0 q ≤ ownerCredit I d ∅ 0 q + (if q ∈ pkt then 3 else 0) := by
    by_cases m : q ∈ pkt
    · rw [ite_eq_left m]
      apply le_trans _ (Nat.le_add_left ..)
      unfold ownerCredit
      cases DCH.Merger.phase (J.side d).toFinset (J.side (!d)).toFinset ∅ q <;> simp [Phase.credit]
    rw [ite_eq_right m,Nat.add_zero]
    exact retained_credit edit (fun _ _ _ _ h _ => h) d 0 m
  have bound := Finset.sum_le_sum one
  have filt : U.filter (fun q => q ∈ pkt) = pkt.toFinset := by ext; simp [U]; tauto
  rw [Finset.sum_add_distrib,onU before,onU after,← Finset.sum_filter,filt,
    Finset.sum_const,smul_eq_mul,Nat.mul_comm] at bound
  exact bound.trans (Nat.add_le_add_left (Nat.mul_le_mul_left 3 (List.toFinset_card_le pkt)) _)

theorem ticket_columns (step : PosState.TicketStep I b p pkt J) :
    columns J ≤ columns I + 6*pkt.length := by
  rw [← step.result]
  have bound := Nat.add_le_add (column_side step.edit false) (column_side step.edit true)
  rw [Nat.add_add_add_comm] at bound
  exact bound.trans (Nat.add_le_add_left (by omega) _)

theorem ticket_drops (step : PosState.TicketStep I b p pkt J) (selected : Finset Point) :
    credit J selected factor +
      (drops I J pkt selected selected false ∪ drops I J pkt selected selected true).card ≤
      credit I selected factor + 1 + 81*pkt.length := by
  obtain ⟨_,edit,rfl,_⟩ := step
  obtain ⟨A,B,l,r,_,e⟩ := disjoint_charges (I:=I) (K:=I.replace b p pkt)
    (L:=pkt) (old:=selected) (new:=selected)
  rw [←e]
  exact (Nat.le_add_right _ _).trans (Ledger.pay edit (fun _ _ _ _ h _ => h) l r)

end DCH.Unified.Merger.PhysMergerFinal.Finish.Codec
