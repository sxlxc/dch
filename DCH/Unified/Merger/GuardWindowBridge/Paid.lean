module

public import DCH.Unified.Merger.GuardWindowBridge.Clock
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.GuardWindowBridge
open PointerMachine HeapFrame DCH.Merger DCH.Merger.Physical DCH.Unified.JoinDelete
open DCH.JoinDelete.Physical (Directory)
open MergerReplace CertRefine PerturbCmp Filter PhysMergerImpl MergerBands GuardWindow
open FingerTree24Mut (Step)
open scoped Classical

namespace Billing
open MergerCharges

private theorem sum_price {work init finish drops fixed extra l r : ℕ}
    (w : work ≤ fixed*(1+l+r)+extra*drops)
    (d : finish+drops+r ≤ init+1+81*l) :
    work+finish ≤ init+(fixed+81)*(1+l+r)+extra*drops := by
  rw [Nat.add_mul fixed];omega

variable {I : Inputs} {side : Bool} {v : SpliceView} {L : List Point} {a : Damage}
    {qs : List Queue.Ticket} {rs : List SearchResult} {moved events : Finset Point}
local notation "J" => I.replace side v.old L
local notation "N" => 1 + List.length L + List.length (Inputs.report I J)
local notation "S" => List.toFinset (Inputs.side I (!side))
local notation "V" => List.toFinset (Inputs.side I side)
local notation "T" => List.toFinset (Inputs.side J side)

theorem settle {old new A B : Finset Point} {m f w reserve : ℕ}
    (edit : LegalReplace I side v.old L)
    (keep : BridgeCode.PreservesSelections I J old new)
    (l : Ledger.Charges I J L old new false A) (r : Ledger.Charges I J L old new true B)
    (work : w ≤ f*(N)+m*(A.card+B.card)) :
    w + priced m J new reserve ≤ priced m I old reserve + (f+81+81*(unitPrice+m))*(N) := by
  have drop := Ledger.pay edit keep l r
  have bill := Ledger.paid_scaled (extra:=m) (a:=f+81) (b:=m)
    (ticks:=w) edit keep l r (sum_price work drop) (TreeBill.idle reserve)
    (base:=0) (per:=0) (Nat.zero_le _) (by omega)
  simpa only [Nat.add_zero] using bill

theorem paid {baseRows h pool} {x y : Direction.Plan} {p reserve : ℕ}
    (edit : Dispatch.Edit I side v.old L) (u : Archive S V T I moved events)
    (family : Family I side v L a qs) (tape : Queue.Tape h baseRows pool qs)
    (hit : List.Forall₂ Queue.Sound qs rs) (count : qs.length ≤ 2*L.length+12)
    (sizes : x.w.size+y.w.size ≤ 432*(1+L.length))
    (spent : x.spent.keys.card+y.spent.keys.card ≤ 4*(L.length+26)) (patch : p ≤ L.length+2) :
    price L.length (I.report J).length p rs x y + priced extra J u.new reserve ≤
      priced extra I u.old reserve + (fixed+81+81*(unitPrice+extra))*(N) := by
  have keep : BridgeCode.PreservesSelections I J u.old u.new := u.passes.preserves edit.legal edit.edit
  have m := moves family edit.legal edit.edit edit.gp edit.gp' edit.dis edit.dis'
    tape hit u.old u.new
  obtain ⟨A,B,l,r,_,eq⟩ := disjoint_charges (I:=I) (K:=J) (L:=L) (old:=u.old) (new:=u.new)
  rw [← eq] at m
  have work := clock (r:=(I.report J).length) hit m count sizes spent patch
  exact settle (reserve:=reserve) (f:=fixed) (m:=extra) edit.edit keep l r work

end Billing

end DCH.Unified.Merger.GuardWindowBridge
