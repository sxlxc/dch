module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.CodecChanges
import Mathlib.Tactic

/-! Charge the bridge searches and the restored compressed representation against the same point ledger. -/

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

def claim (ρ : ℕ) := 6*pointRate + 82*Passage.linearRate + 89*ρ

private theorem claim_arith {a b r m t n c c' s s' d k : ℕ}
    (col : c' ≤ c + 6*n)
    (drops : s' + d ≤ s + 1 + 81*n)
    (search : k ≤ r*(1+n+d)) :
    k + (t + a*c' + b*s' + r*(s'+c')) ≤
      t + a*c + b*s + r*(s+c) + (6*a + 82*b + 89*r)*(1 + n + m) := by
  have h₁ := Nat.mul_le_mul_left a col
  have h₂ := Nat.mul_le_mul_left b drops
  have h₃ := Nat.mul_le_mul_left r drops
  have h₄ := Nat.mul_le_mul_left r col
  ring_nf at h₁ h₂ h₃ h₄ search ⊢
  omega

theorem capital_step {A B : Inputs} {v : Point} {vs : List Point}
    (old : painted τ I K = A) (now : painted τ J G = B)
    (step : PosState.TicketStep A b v vs B)
    (len : vs.length = pkt.length)
    (search : let chosen := marks τ x
      let ds := drops A B vs chosen chosen
      k₁ + k₂ ≤ ρ * (1 + pkt.length + (ds false ∪ ds true).card)) :
    k₁ + k₂ + Traversal.capital ρ J G (candidate x y ll rr stream) τ ≤
      Traversal.capital ρ I K x τ + claim ρ * (1 + pkt.length + (I.report J).length) := by
  unfold Traversal.capital Traversal.extra Passage.capital Passage.account claim
  rw [candidate_marks,candidate_reserve,old,now,←len]
  rw [←len] at search
  exact claim_arith (ticket_columns step) (ticket_drops step (marks τ x)) search

def searchRate := 1000 * queueRate

theorem enough (width : 1000 ≤ α) :
    searchRate ≤ Traversal.rate + Traversal.supplement α β := by
  have one : queueRate ≤ backRate := by unfold backRate; omega
  unfold Traversal.supplement searchRate
  have bound := Nat.mul_le_mul (show 1000 ≤ 2+α by omega) one
  rw [Nat.mul_comm (2+α)] at bound
  omega

def MeterPrice (I J : Inputs) (K G : Finset Point) (b : Bool) (pkt : List Point) (k₁ k₂ : ℕ) :=
  ∀ᶠ τ in levels, ∀ old new_ : Finset Point,
    let ds := drops (painted τ I K) (painted τ J G)
      ((DisjointCoreFront.packet false b pkt).map (TaggedPoint.eval τ)) old new_
    k₁ + k₂ ≤ searchRate * (1 + pkt.length + (ds false ∪ ds true).card)

theorem settle_deep (edit : PerturbedEdit I K b p pkt J G false)
    (cost : MeterPrice I J K G b pkt k₁ k₂) (paid : searchRate ≤ ρ) :
    k₁ + k₂ + Traversal.balance ρ J G (candidate x y ll rr stream) ≤
      Traversal.balance ρ I K x + claim ρ * (1 + pkt.length + (I.report J).length) := by
  have old := Traversal.near ρ edit.pivot.2.2.1 K x
  have new := Traversal.settled ρ edit.pivot.2.2.2 G (candidate x y ll rr stream)
  obtain ⟨τ,prev,next,bill,step,_,len,_⟩ := (old.and_eventually (new.and (cost.and edit.geometry))).exists
  exact (Nat.add_le_add_left next _).trans
    ((capital_step (τ:=τ) (K:=K) (G:=G) (I:=I) (J:=J) rfl rfl step len
      ((bill (marks τ x) (marks τ x)).trans (Nat.mul_le_mul_right _ paid))).trans
        (Nat.add_le_add_right prev _))

end DCH.Unified.Merger.PhysMergerFinal.Finish.Codec
