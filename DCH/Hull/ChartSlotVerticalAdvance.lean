module

public import DCH.Hull.ChartSlotVerticalSingle
import Mathlib.Tactic

/-! Branch on the saved root. On a genuine return the first caller uses the tested child edge and pays the amortized cost of that exact implementation result. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary
open PointerMachine HeapFrame JoinDelete.Physical
open Merger.Physical.SourceSplice (setField set_keys set_read)
open scoped Classical
variable {H K J : Rows 9} {base node i j n : ℕ}

namespace Descent
open Merger.Physical.BridgeCode (Script Atom ops assign)
open Lift (Kept)

variable {s t u : Machine} {m k z frame : Rows 6} {mate : ℕ → ℕ}
  {b parent child leaf last : ℕ}

open JoinDelete
variable {p : Point} {side : Bool} {R : Finset Point}
  {σ : Type} {op : Merger.Operations σ} {fn : σ → Merger.Inputs → Merger.LocatorTable → Prop}
  {φ : σ → ℕ} {C : ℕ} {d : JoinDelete.Physical.Directory}
  {rep : Rows 9 → ℕ → σ → Merger.Inputs → Merger.LocatorTable → Prop}
  {M : Bool → Lift.Code 10} {cap dir handle a slot : ℕ}

def advance (M : Bool → Lift.Code 10) : Program := .branch rootTest (.skip ..) (merge M)

def Resident (fn : σ → Merger.Inputs → Merger.LocatorTable → Prop)
    (rep : Rows 9 → ℕ → σ → Merger.Inputs → Merger.LocatorTable → Prop)
    (cap : ℕ) (d : JoinDelete.Physical.Directory) (p : Point)
    (H : Rows 9) (s : Machine) :=
  ∀a slot leaf last dir handle side, Site H d p a slot leaf last dir handle side s →
    H.keys.card≤cap ∧ ∃R cache loc, rep H dir cache (input p side R) loc ∧
      fn cache (input p side R) loc ∧ p∈UpperChain ({p}∪R) ∧ loc.locate p=handle

inductive Advanced (op : Merger.Operations σ)
    (fn : σ → Merger.Inputs → Merger.LocatorTable → Prop)
    (rep : Rows 9 → ℕ → σ → Merger.Inputs → Merger.LocatorTable → Prop)
    (φ : σ → ℕ) (C : ℕ) (d : JoinDelete.Physical.Directory) (p : Point)
    (H : Rows 9) (s : Machine) (node i : ℕ) : ℕ → Rows 9 → Machine → ℕ → Prop
  | root {J : Rows 9}
      (done_ : Popped d p J H node i 0 node i s) :
      Advanced op fn rep φ C d p H s node i 0 H s 1
  | next {n a slot leaf last dir handle : ℕ} {side : Bool}
      {K : Rows 9} {t : Machine} {ans : Merger.CallResult σ} {cost : ℕ}
      {R : Finset Point} {cache : σ} {loc : Merger.LocatorTable}
      (left : ReturnStack H (d.base p) node i n a slot)
      (entry : Site H d p a slot leaf last dir handle side s)
      (old : rep H dir cache (input p side R) loc)
      (represented : fn cache (input p side R) loc)
      (same : loc.locate p=handle)
      (result : Merged op rep d p side dir handle cache (input p side R) s t H K ans)
      (paid : Account fn φ C cache loc p side R ans)
      (charge : cost+7*φ ans.state≤7*φ cache+(7*C+87)*(1+(newlyVisible ({p}∪R) R).length)+1) :
      Advanced op fn rep φ C d p H s node i (n+1) K t cost

theorem advance_runs (hs : Merger.Spec op fn φ C)
    (contract : ForkPath.Replace M op d rep cap)
    (safe : ∀side,RecordFields.Growing (M side)) (ok : Ready s H mate m frame)
    (closed : Lift.Closed H) (saved : s.reg 11=.ptr i)
    (wait : WaitingAt H d p node i n s) (access : Resident fn rep cap d p H s) :
    ∃t k K next cost,(advance M).Runs s t cost (s.size+2*(cap-H.keys.card)) ∧
      Ready t K next k frame ∧ Kept H m mate K k next ∧
      Advanced op fn rep φ C d p H s node i n K t cost := by
  cases wait with
  | root done_ =>
    have yes : rootTest.target s=some true := by
      rw [rootTest,Comparison.target,done_.prior,saved];simp
    have run := Routine.branch_runs (P:=.skip ..) (Q:=merge M) yes (Routine.skip_runs s)
    exact ⟨s,m,H,mate,1,run.mono (by decide) (by omega),ok,.refl _ _ _,.root done_⟩
  | next left args pick notTop =>
    obtain ⟨dir,handle,entry⟩ := site args pick
    obtain ⟨fit,R,cache,loc,old,represented,hit,same⟩ := access _ _ _ _ _ _ _ entry
    obtain ⟨t,k,K,next,ans,cost,run,ready,keep,result,paid,charge⟩ :=
      single_runs hs contract (safe _) ok closed entry cache loc old represented hit same fit
    have go := Routine.branch_runs (P:=.skip ..) (Q:=merge M) notTop run
    exact ⟨t,k,K,next,cost+1,go.mono (by omega) (by omega),ready,keep,
      .next left entry old represented same result paid (by omega)⟩

end Descent

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary
