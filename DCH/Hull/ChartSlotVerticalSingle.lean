module

public import DCH.Hull.ChartSlotVerticalMerge
import Mathlib.Tactic

/-! A singleton cut determines a legal replacement on either side. Charge the actual packed trace and obtain the public ordered locator list, survivor addresses and potential from the very same result. -/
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

def input (p : Point) (side : Bool) (R : Finset Point) := inputsAt side {p} R

theorem single_legal (hit : p∈UpperChain ({p}∪R)) :
    Merger.LegalReplace (input p side R) side p [] ∧
    (input p side R).replace side p []=inputsAt side ∅ R := by
  have rem : Removal (fun _ => true) {p} ∅ p :=
    ⟨Finset.empty_subset _,by simp,fun q hq ne _ => (ne (Finset.mem_singleton.mp hq)).elim⟩
  have empty : UpperChain ∅=[] := List.eq_nil_iff_forall_not_mem.mpr (fun q hq =>
    Finset.notMem_empty q (upperVertices_subset _ (mem_upperChain.mp hq)))
  simpa [input,newlyVisible,empty] using rem.legal_call side hit (by simp)

theorem report_single (hit : p∈UpperChain ({p}∪R)) :
    (input p side R).report ((input p side R).replace side p [])=newlyVisible ({p}∪R) R := by
  rw [(single_legal hit).2]
  simp [input,Merger.Inputs.report,newlyVisible]

structure Account (fn : σ → Merger.Inputs → Merger.LocatorTable → Prop) (φ : σ → ℕ) (C : ℕ)
    (cache : σ) (loc : Merger.LocatorTable) (p : Point) (side : Bool) (R : Finset Point)
    (ans : Merger.CallResult σ) : Prop where
  legal : Merger.LegalReplace (input p side R) side p []
  result : ∃out,fn ans.state (inputsAt side ∅ R) out ∧
    ans.output=(newlyVisible ({p}∪R) R).map out.locate ∧
    ∀q∈UpperChain ({p}∪R), q∈UpperChain R → out.locate q=loc.locate q
  charge : ans.time+φ ans.state≤φ cache+C*(1+(newlyVisible ({p}∪R) R).length)
  memory : ans.peak≤C*(1+(input p side R).left.length+(input p side R).right.length)

theorem account (hs : Merger.Spec op fn φ C) (cache : σ) (loc : Merger.LocatorTable)
    (hit : p∈UpperChain ({p}∪R)) (ok : fn cache (input p side R) loc)
    {ans : Merger.CallResult σ} (call : op.replace cache side (loc.locate p) [] ans) :
    Account fn φ C cache loc p side R ans := by
  have legal := single_legal (side:=side) hit
  obtain ⟨out,res,report,keep,time,peak⟩ :=
    hs.replace_correct _ _ _ ok _ _ _ legal.1 _ call
  rw [report_single hit] at report
  rw [legal.2] at res keep
  rw [report,List.length_map] at time
  refine ⟨legal.1,⟨out,res,report,?_⟩,by simpa using time,by simpa using peak⟩
  simpa [input] using keep

theorem single_runs (hs : Merger.Spec op fn φ C)
    (contract : ForkPath.Replace M op d rep cap)
    (safe : RecordFields.Growing (M side)) (ok : Ready s H mate m frame) (closed : Lift.Closed H)
    (entry : Site H d p a slot leaf last dir handle side s)
    (cache : σ) (loc : Merger.LocatorTable)
    (resident : rep H dir cache (input p side R) loc) (abstract_ : fn cache (input p side R) loc)
    (hit : p∈UpperChain ({p}∪R)) (same : loc.locate p=handle) (fit : H.keys.card≤cap) :
    let L := newlyVisible ({p}∪R) R
    ∃t k K next ans cost, (merge M).Runs s t cost (s.size+2*(cap-H.keys.card)) ∧
      Ready t K next k frame ∧ Kept H m mate K k next ∧
      Merged op rep d p side dir handle cache (input p side R) s t H K ans ∧
      Account fn φ C cache loc p side R ans ∧
      cost+7*φ ans.state≤7*φ cache+(7*C+87)*(1+L.length) := by
  obtain ⟨t,k,K,next,ans,run,done_,keep,receipt⟩ := merge_runs contract safe ok closed entry cache
    _ loc resident (single_legal hit).1 same fit
  rw [report_single hit] at run
  have chosen := receipt.chosen
  rw [←same] at chosen
  have paid := account hs cache loc hit abstract_ chosen
  refine ⟨t,k,K,next,ans,_,run,done_,keep,receipt,paid,?_⟩
  have bill := paid.charge
  rw [add_mul,mul_assoc, mul_add 87]
  omega

end Descent

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary
