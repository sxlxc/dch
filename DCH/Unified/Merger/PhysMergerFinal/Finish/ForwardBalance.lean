module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.OpeningPrice
public import DCH.Unified.Merger.PhysMergerFinal.Finish.ForwardCosts
import Mathlib.Tactic

/-! A single natural-valued balance for the forward and reverse work.
It accounts for every contact, visible ray, and splitter restoration.
The temporary forward index and reverse prepass are both included. -/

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
variable {root : ℕ} {I J : Inputs} {K G : Finset Point} {u : Name} {b flip : Bool}
  {p : Point} {xs : List Point} {h f : Heap} {src out : Start.Memory} {mid : Start.CursorMem}
  {job : Start.Work root I J K G u b flip p xs h f src out}
open Start
open Start.Refinement (First RunMem Slots arena active)
open TwoPhaseEngine
open DisjointCoreTwoPhase (R_tp port saved)
open GuardWindowBridge.Schedule (Event)
variable {a : Start.Enclosed job mid} {target : RunMem} {elapsed : ℕ} {τ : Params}
  {N : ℕ} {events : List Event} {div : Heap}

open DisjointCoreTwoPhase
open Start.Bridge (Taken Searches sorting)
variable {s y : DisjointCoreTwoPhase.State} {work : ℕ} {initial final : Refine.Scratch}

open Start.Refinement (preparation prepareRate extras)
open Start.Launch (oldInner oldOuter edited)
open ColumnRay Historical MergerCharges
open Mixed.Sweep (Wide)

variable {first : First a target elapsed τ}

open DCH.Merger.Physical BridgeCode
open PhysMergerStep Fusion Overlay
open DisjointCoreWindow.History

open MergerReplace

open CertRefine (credit credit_le)

namespace Traversal

variable {x : Data} {ρ fee : ℕ}

def extra (I : Inputs) (selected : Finset Point) :=
  credit I selected factor + columns I

def capital (ρ : ℕ) (I : Inputs) (K : Finset Point) (x : Data) (τ : Params) :=
  Passage.capital I K x τ + ρ * extra (painted τ I K) (marks τ x)

theorem extra_small (I : Inputs) (selected : Finset Point) :
    extra I selected ≤ (factor+7)*(I.left.length+I.right.length) := by
  have col : columns I ≤ (I.left.length + I.right.length) * 3 := by
    have bound := certificatePotential_le I.left.toFinset I.right.toFinset ∅ ∅ 0
    exact bound.trans (Nat.mul_le_mul_right _ (Nat.add_le_add (List.toFinset_card_le _)
      (List.toFinset_card_le _)))
  have paint := credit_le I selected factor
  rw [Nat.mul_comm] at paint col
  unfold extra
  rw [Nat.add_mul] at paint ⊢
  omega

theorem fall (d : Passage first s y events div initial final work)
    (step : PaintedStep first) {c : SpineCore.Columns}
    (geo : SpineCore.Geometry τ (painted τ I K) job.x h c) (posted : d.Posted x) :
    extra (painted τ J G) (marks τ x) + first.pass.picked + damage job τ ≤
      extra (painted τ I K) (marks τ job.x) + 103 + 87*xs.length := by
  have bound := (Finset.card_le_card (Selection.overlap first step geo)).trans (prior_small first)
  have pay := pick_payment step d.keep d.selected bound
  have damages := damage_bound first
  rw [end_columns,start_columns step] at damages
  have new : Second.marked τ d.fresh = marks τ x := (Selection.observations posted).2
  rw [new] at pay
  unfold extra
  omega

def timeRate (ρ : ℕ) := Passage.costRate + 96 * Passage.linearRate + 104 * ρ

private theorem add_cost (a b t m n r p q c x y z w u : ℕ)
    (base : t + y ≤ x + a*(1+n)+b*m+c)
    (le : m ≤ 96) (drop : w+p+q ≤ z+103+87*n)
    (bill : c ≤ r*(1+n+p+q)+u) :
    t+(y+r*w) ≤ x+r*z + (a+96*b+104*r)*(1+n)+u := by
  have aux := Nat.mul_le_mul_left b le
  have shift := Nat.mul_le_mul_left r drop
  ring_nf at base aux shift bill ⊢
  omega

theorem step_cost (d : Passage first s y events div initial final work)
    (now : Current job τ) (step : PaintedStep first) {c : SpineCore.Columns}
    (geo : SpineCore.Geometry τ (painted τ I K) job.x h c)
    {g : Heap} (graph : Graph x root g) (cert : Certificate τ (painted τ J G) x)
    (posted : d.Posted x)
    (bill : C_slice*first.pass.tested ≤ ρ*(1+xs.length+first.pass.picked+damage job τ)+fee) :
    frontTime xs + (elapsed + 1 + work) + capital ρ J G x τ ≤
      capital ρ I K job.x τ + timeRate ρ * (1 + xs.length) + fee :=
  add_cost _ _ _ _ _ _ _ _ _ _ _ _ _ _ (d.posted now step geo graph cert posted)
    (opening_moves job) (fall d step geo posted) bill

def deposits (ρ : ℕ) (I : Inputs) (K : Finset Point) (x : Data) : Set ℕ :=
  {n | ∀ᶠ τ in levels, n ≤ capital ρ I K x τ}

def balance (ρ : ℕ) (I : Inputs) (K : Finset Point) (x : Data) :=
  sSup (deposits ρ I K x)

def depositRate (ρ : ℕ) := Passage.depositRate + ρ * ((factor+7)*8)

theorem cap (ρ : ℕ) (ok : I.Legal) (K : Finset Point) (x : Data) :
    ∀ᶠ τ in levels, capital ρ I K x τ ≤
      (1+oracleCost)*x.reserve + depositRate ρ * volume I := by
  filter_upwards [TieBookWrapper.padded ok K,Passage.cap ok K x] with τ pad base
  rw [capital,depositRate,Nat.add_mul Passage.depositRate,← Nat.add_assoc,Nat.mul_assoc ρ,Nat.mul_assoc (factor+7)]
  apply Nat.add_le_add base
  apply Nat.mul_le_mul_left
  apply (extra_small _ _).trans
  apply Nat.mul_le_mul_left
  rw [pad.left,pad.right]
  unfold TieBookWrapper.volume
  omega

theorem deposit_le (ρ : ℕ) (ok : I.Legal) (K : Finset Point) (x : Data) :
    (1+oracleCost)*x.reserve + depositRate ρ * volume I ∈ upperBounds (deposits ρ I K x) := by
  intro n m
  change ∀ᶠ τ in levels, n ≤ capital ρ I K x τ at m
  obtain ⟨_,one,two⟩ := (Eventually.and m (cap ρ ok K x)).exists
  exact one.trans two

theorem occupied (ρ : ℕ) (I : Inputs) (K : Finset Point) (x : Data) :
    (deposits ρ I K x).Nonempty :=
  ⟨0,show ∀ᶠ τ in levels, 0 ≤ capital ρ I K x τ from Eventually.of_forall fun _ => Nat.zero_le _⟩

theorem creationBound (ρ : ℕ) (ok : I.Legal) (K : Finset Point) (x : Data) :
    balance ρ I K x ≤ charge I x + depositRate ρ * volume I := by
  apply (csSup_le (occupied ρ I K x) (deposit_le ρ ok K x)).trans
  exact Nat.add_le_add_right ((Nat.le_add_left ..).trans (Nat.le_add_right ..)) _

theorem settled (ρ : ℕ) (ok : I.Legal) (K : Finset Point) (x : Data) :
    ∀ᶠ τ in levels, balance ρ I K x ≤ capital ρ I K x τ :=
  Nat.sSup_mem (occupied ρ I K x) ⟨_,deposit_le ρ ok K x⟩

theorem near (ρ : ℕ) (ok : I.Legal) (K : Finset Point) (x : Data) :
    ∃ᶠ τ in levels, capital ρ I K x τ ≤ balance ρ I K x := by
  intro larger
  exact Nat.not_succ_le_self _ (le_csSup (s:=deposits ρ I K x) ⟨_,deposit_le ρ ok K x⟩
    (show balance ρ I K x + 1 ∈ deposits ρ I K x from larger.mono fun _ h => Nat.lt_of_not_ge h))

theorem settle (edit : PerturbedEdit I K b p xs J G flip)
    {g : Heap} {u' : Name} (graph : Graph x root g) (logical : Logical x J G u')
    (output : ∀ᶠ τ in levels, ∃ first : First a target elapsed τ,
      ∃ d : Passage first s y events div initial final work, d.Posted x ∧
        C_slice*first.pass.tested ≤ ρ*(1+xs.length+first.pass.picked+damage job τ)+fee) :
    frontTime xs + (elapsed + 1 + work) + balance ρ J G x ≤
      balance ρ I K job.x + timeRate ρ * (1+xs.length) + fee := by
  have old := near ρ edit.pivot.2.2.1 K job.x
  have all := (current job logical.legal).and
    (edit.geometry.and (job.post.links.and (logical.cert.and ((settled ρ logical.legal G x).and output))))
  obtain ⟨τ,less,now,⟨step,_⟩,⟨_,geo,_⟩,cert,new,first,d,posted,bill⟩ :=
    (old.and_eventually all).exists
  have trace := step_cost d now step geo graph cert posted bill
  omega

/-- Both physical sweeps cost linear amortized time, including initialization,
classification, and reclamation of the temporary indices. -/
theorem recorded (edit : PerturbedEdit I K b p xs J G flip)
    {g : Heap} {u' : Name} (graph : Graph x root g) (logical : Logical x J G u')
    (output : ∀ᶠ τ in levels, ∃ first : First a target elapsed τ,
      ∃ d : Passage first s y events div initial final work, d.Posted x) :
    frontTime xs + (elapsed + 1 + work) + balance rate J G x ≤
      balance rate I K job.x + timeRate rate * (1+xs.length) := by
  have old := near rate edit.pivot.2.2.1 K job.x
  have all := (current job logical.legal).and
    (edit.geometry.and (job.post.links.and (logical.cert.and ((settled rate logical.legal G x).and output))))
  obtain ⟨τ,less,now,⟨step,_⟩,⟨_,geo,_⟩,cert,new,first,d,posted⟩ :=
    (old.and_eventually all).exists
  obtain ⟨_,_,_,bill⟩ := charged first
  have trace := step_cost (ρ:=rate) (fee:=0) d now step geo graph cert posted
    (by rw [Nat.add_zero]; exact bill)
  omega

end Traversal

end DCH.Unified.Merger.PhysMergerFinal.Finish
