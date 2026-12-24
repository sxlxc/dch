module
public import DCH.Unified.Merger.PhysMergerFinal.Forward.Registers
public import DCH.Unified.Merger.PhysMergerFinal.Forward.Selected
import Mathlib.Tactic

/-! Record the dividing fingers before the contact and ray routines
overwrite the classification registers. -/
@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Start.Forward
open TwoPhaseEngine TwoPhaseEngine.Refine
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open MergerBands MergerCharges CertRefine ColumnRay SymbolicApply PerturbCmp Overlay
open TieBookWrapper (Heap)
open scoped Classical

open FingerTree24Mut (Step)

variable {S T : Finset Point} {H : Finset Shortcut} {τ : Params} {sd : Bool}
  {s t y : State} {j : Job S T H} {x : Data} {g h base : Heap} {w : Word} {n i : ℕ}
  {loc : Point → Loc} {start : Point} {c : PointCertificate S T H} {l r : ColumnRay.Shot}
  {js : List (Job S T H)} {done : List SiteData}


variable {a b : Loc} {east : Bool}

open FingerTree24Mut (Item Tree24Model)
variable {vs : List Loc} {xs : List Item} {o : Heap} {d : Span}

open Contact (Bank)
open GuardWindowBridge Schedule


variable {z : Aux} {u v : Triple} {k m limit : ℕ} {extra : Contact.Bank}


def pushMarked : TripleCode := .seq (primary (port 27)) (pushClear.bank R_tp) Decode.label

def branch (inv : Bool) : Code := .seq jump ((carry inv).toRoutine jump)
    ((if inv then scanBatch else pushMarked).bank 9)

def route : Code :=
  ifEq (main (primary (port 0))) (main (primary (slot (arg 8)))) (parked.toRoutine jump)
    (ifEq (main (middle (port 14))) (main (primary (slot (arg 9)))) (branch false) (branch true))

def round : Code := .seq jump (preload.toRoutine jump)
    (.seq jump ((probe.bank R_tp).bank 9) route)

theorem route_park (eq : t.reg (port 0) = t.reg (slot (arg 8))) :
    route.Runs ((triple t y extra).extend z)
      ((triple t y extra).extend (record z xs .pause)) 2 (y.size+9) :=
  (ifEq_true (by rw [main_get',main_get',main_get,main_get,eq]) (parked_runs _ _ _)).mono
    le_rfl (max_le (Nat.le_add_right ..) (Nat.le_add_right ..))

theorem route_branch {inv : Bool} (fork : Fork s t j w g n i l r)
    (ne : t.reg (port 0) ≠ t.reg (slot (arg 8))) (bit : y.reg (port 14) = Shadow.bit inv)
    (br : Divided y xs m)
    (go : (if inv then scanBatch else pushMarked).Runs (triple t y extra) v k (y.size+9)) :
    route.Runs ((triple t y extra).extend z) (v.extend (record z xs (.split inv m)))
      (5+1+k+2) (y.size+9) := by
  have run : (branch inv).Runs ((triple t y extra).extend z) (v.extend (record z xs (.split inv m)))
      (5+1+k) (y.size+9) :=
    (Routine.seq_runs _ (carry_runs inv br) (Routine.bank_runs _ _ go)).mono le_rfl
      (max_le (Nat.le_add_right ..) le_rfl)
  obtain ⟨_,bank,keep,_⟩ := fork
  have zero : t.reg (slot (arg 9)) = .nil := by
    change saved t (arg 9) = _
    rw [keep,bank];exact Function.update_self ..
  have diff : ((triple t y extra).extend z).reg (main (primary (port 0))) ≠
      ((triple t y extra).extend z).reg (main (primary (slot (arg 8)))) := by
    rwa [main_get',main_get',main_get,main_get]
  have test : ((triple t y extra).extend z).reg (main (middle (port 14))) =
      ((triple t y extra).extend z).reg (main (primary (slot (arg 9)))) ↔ inv = false := by
    rw [main_get',main_get',main_get,mid_get,bit,zero];cases inv <;> decide
  unfold route
  cases inv
  · exact (ifEq_false diff (ifEq_true (test.mpr rfl) run)).mono le_rfl
      (max_le (Nat.le_add_right ..) (max_le (Nat.le_add_right ..) le_rfl))
  exact (ifEq_false diff (ifEq_false (mt test.mp (by decide)) run)).mono le_rfl
    (max_le (Nat.le_add_right ..) (max_le (Nat.le_add_right ..) le_rfl))

theorem round_of {a : Contact.Bank} {z' : Aux}
    (go : probe.Runs (Banks.store s.reg (seed a z) s.heap) (twin t y) k limit)
    (step : route.Runs ((triple t y extra).extend z) (v.extend z') m (y.size+9)) :
    round.Runs ((packScan s a extra).extend z) (v.extend z') (3+1+(k+1+m)) (limit+9) := by
  have part := Routine.seq_runs jump ((probe.bank R_tp).bank_runs z (probe.bank_runs extra go)) step
  exact (Routine.seq_runs jump (preload_runs s a extra z) part).mono le_rfl
    (max_le (go.input_size.trans (Nat.le_add_right ..))
      (max_le (Nat.le_add_right ..) (Nat.add_le_add_right go.output_size 9)))

end DCH.Unified.Merger.PhysMergerFinal.Start.Forward
