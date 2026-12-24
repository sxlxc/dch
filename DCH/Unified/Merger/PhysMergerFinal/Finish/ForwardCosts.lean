module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.RayCosts
import Mathlib.Tactic

/-! Charge the actual forward sweeps from their ordered physical reports.
The temporary index starts each raw lookup at the exact predecessor,
so the open interval traversed before classification is empty. -/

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

namespace Traversal
open Set Overlay Refresh
variable {S T U V : Finset Point} {H L : Finset Shortcut} {l r : ℝ}
  {W : EdgeWindows S (discretize T H)} {es : List (PhaseEvent S T H)}
  {rs : List (Refine.Report S T H)}
  {bs : List (SiteBand S V L)} {plans : List (Parcel S T H)}

abbrev Visits (S T : Finset Point) (H : Finset Shortcut) := List (PhaseEvent S T H × Point)

def locate (p : PhaseEvent S T H × Point) :=
  openColumns (UpperChain (discretize T ∅)) p.2.1 p.1.pivot.p.1

def base := 450 + Wing.rate*2 + aboveCode.cost + Wing.C_clip_base + pairRate
def unitRate := pairRate + Wing.C_clip_step

theorem measure (cuts : ∀ k ∈ H, k.Local (upperClosure S) (upperClosure T))
    (model : RoofSite S T (discretize T H) H l r)
    (log : DispatchLog W l r es)
    (e : PhaseEvent S T H) (mem : e ∈ es) (start : Point) :
    Refine.measured (e,start) ≤ base + Wing.rate*locate (e,start) +
      pairRate*inner e + unitRate*visible e := by
  cases e with
  | selected x y v c =>
    have eq := (log.realized _ mem).1
    simp only [Refine.measured,Refine.classifyFee,Refine.normalCost,inner,visible,locate,base,unitRate,
      PhaseEvent.innerCharge,PhaseEvent.pivot,PhaseEvent.low,PhaseEvent.high,eq,
      Nat.add_mul,Nat.mul_add,Nat.mul_zero]
    omega
  | inverted x y v a b =>
    have bound := pair cuts model log mem
    rw [Nat.mul_add,Nat.mul_add,Nat.mul_one] at bound
    simp only [Refine.measured,Refine.classifyFee,locate,base,unitRate,PhaseEvent.pivot,
      Nat.mul_add Wing.rate,Nat.add_mul]
    omega

theorem total (cuts : ∀ k ∈ H, k.Local (upperClosure S) (upperClosure T))
    (model : RoofSite S T (discretize T H) H l r)
    (log : DispatchLog W l r es)
    {entries : Visits S T H} (sub : entries.map Prod.fst ⊆ es) :
    (entries.map Refine.measured).sum ≤ base*entries.length +
      Wing.rate*(entries.map locate).sum +
      pairRate*((entries.map Prod.fst).map inner).sum +
      unitRate*((entries.map Prod.fst).map visible).sum := by
  induction entries with
  | nil => simp
  | cons p tail ih =>
    obtain ⟨e,start⟩ := p
    rw [List.map_cons,List.cons_subset] at sub
    have hd := measure cuts model log e sub.1 start
    have tl := ih sub.2
    simp only [List.length_cons,List.map_cons,List.sum_cons,Nat.mul_succ,
      Nat.mul_add Wing.rate,Nat.mul_add pairRate,Nat.mul_add unitRate]
    omega

theorem perm {entries : Visits S T H}
    (eq : (entries.map Prod.fst : Multiset _) = Refine.reportEvents rs) :
    (entries.map Prod.fst).Perm (rs.flatMap Prod.snd) := by
  suffices Refine.reportEvents rs = (rs.flatMap Prod.snd : Multiset _) from
    Multiset.coe_eq_coe.mp (eq.trans this)
  clear eq
  induction rs with
  | nil => simp [Refine.reportEvents]
  | cons r rs ih =>
    simp only [Refine.reportEvents,List.map_cons,List.sum_cons,List.flatMap_cons,←Multiset.coe_add]
      at ih ⊢
    rw [ih]

theorem size (first : First a target elapsed τ) : first.reports.length ≤ 24 := by
  have short {S T : Finset Point} {H : Finset Shortcut} (plans : List (Parcel S T H)) :
      (plans.flatMap Parcel.jobs).length ≤ plans.length := by
    induction plans with
    | nil => exact le_rfl
    | cons plan tail ih =>
      cases plan <;> simp only [List.flatMap_cons,Parcel.jobs,List.length_cons,
        List.length_nil,List.length_append] <;> omega
  rw [←first.ordered.sweep.reports.length_eq]
  exact (short first.pass.plans).trans (first.pass.origins.length_eq.symm.trans_le job.small)

def rate := base + pairRate + 56 * unitRate + 24 * C_slice

private theorem combine (a b c d w n r k i u z m : ℕ)
    (le : u ≤ 6*n + 50) (left : i ≤ k) (right : r ≤ 24)
    (sum : z ≤ a*m + w + b*i + c*u) :
    z+d*r ≤ (a+b+56*c+24*d)*(1+n+m+k) + w := by
  have ub := Nat.mul_le_mul_left c le
  have lb := Nat.mul_le_mul_left b left
  have rb := Nat.mul_le_mul_left d right
  ring_nf at ub lb rb ⊢
  omega

theorem charged (first : First a target elapsed τ) :
    ∃ entries : Visits (oldInner job τ) (edited job τ) (Launch.family job τ),
      (entries.map Prod.fst).Perm (first.reports.flatMap Prod.snd) ∧
      (∀ p ∈ entries, Forward.Nearest p) ∧
      C_slice * first.pass.tested ≤ rate * (1+xs.length+first.pass.picked+damage job τ) := by
  obtain ⟨entries,hist,len,pos,bill⟩ := first.ordered.near
  have eq := perm hist
  let stack := Reverse.history first
  let geo := stack.repaired.geometry
  have log := stack.fragments.dispatch geo.roofSite
  have count := total (S:=oldInner job τ) (T:=edited job τ) (H:=Launch.family job τ) geo.cuts geo.roofSite log eq.subset
  rw [len,(eq.map inner).sum_eq,(eq.map visible).sum_eq] at count
  have zero : (entries.map locate).sum = 0 := by
    apply List.sum_eq_zero
    intro n m
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp m
    exact (pos _ hp).2.2
  have result := bill.trans (combine _ _ _ _ _ _ _ _ _ _ _ _ (visible_sum first)
    (stationary first) (size first) count)
  rw [zero,Nat.mul_zero,Nat.add_zero] at result
  exact ⟨entries,eq,pos,result⟩

end Traversal


end DCH.Unified.Merger.PhysMergerFinal.Finish
