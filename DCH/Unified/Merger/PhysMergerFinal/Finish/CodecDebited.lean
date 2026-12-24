module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.CodecCapital
import Mathlib.Tactic

/-! The actual receipt for the two temporary bridge queries suffices for the full deep-edit time and space budget. -/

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

def Estimates : Prop :=
  ∀ {root I K u J G b p pkt h g f x y a lo hi vs done_ k₁ k₂ ll rr win} {s t : Whole},
    Meter x y J G lo a.pivot hi k₁ k₂ →
    Repaired root I J K G u b p pkt h g f s t x y a lo hi vs done_ k₁ k₂ ll rr win →
    EmptyIndex y → MeterPrice I J K G b pkt k₁ k₂

def allotment (α β : ℕ) := claim (Traversal.rate + Traversal.supplement α β)

theorem debited (width : 1000 ≤ α) (prices : Estimates) :
    Charging (Traversal.indexed α β) (allotment α β) := by
  intro D root I K u k h J G b p pkt g f x y a lo hi vs done_ k₁ k₂ ll rr win s t
    funds repaired empty receipt q u' stream proposal
  obtain ⟨_,phase,_⟩ := repaired.prior
  exact settle_deep (x:=x) (y:=y) (ll:=ll) (rr:=rr) (stream:=stream)
    phase.ready.inside.call (prices receipt repaired empty) (enough (β:=β) width)

theorem deep_debited (width : 1000 ≤ α) (prices : Estimates)
    (restore : Reconstruction (Traversal.indexed α β)) :
    EditRuns (Traversal.indexed α β) true controller_room (price (allotment α β)) (process armed) :=
  deep restore activate (debited width prices) fun e => e.2.2.1

end DCH.Unified.Merger.PhysMergerFinal.Finish.Codec
