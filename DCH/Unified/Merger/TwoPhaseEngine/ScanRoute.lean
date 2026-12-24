module
public import DCH.Unified.Merger.TwoPhaseEngine.ContactBatch
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.TwoPhaseEngine.Refine
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open MergerBands MergerCharges CertRefine ColumnRay SymbolicApply PerturbCmp Overlay
open TieBookWrapper (Heap)
open scoped Classical

variable {S T : Finset Point} {H : Finset Shortcut} {τ : Params} {sd : Bool}
  {s t y : State} {j : Job S T H} {x : Data} {g h base : Heap} {w : Word} {n i : ℕ}
  {loc : Point → Loc} {start : Point} {c : PointCertificate S T H} {l r : ColumnRay.Shot}
  {js : List (Job S T H)} {done : List SiteData}

open Contact (Bank)

def scanTrim : TripleCode := .seq (primary (port 27)) scanInverted deleteBoth

theorem scanTrim_runs {a b u : State} {extra : Bank} {k m : ℕ}
    (find : scanInverted.Runs (triple t y extra) (scanned t a b) k y.size)
    (cut : deleteBoth.Runs (scanned t a b) (held u a b) m b.size) :
    scanTrim.Runs (triple t y extra) (held u a b) (k+1+m) y.size :=
  (Routine.seq_runs _ find cut).mono le_rfl (max_le le_rfl find.output_size)

theorem charge_delete {j : Job S T H} {k m : ℕ} {ps qs : List SiteData}
    (bill : TreeBill.Trace (siteReserve j.z) (archiveReserve ps) [(k,opFee)])
    (paid : m + archiveReserve qs ≤ archiveReserve ps) :
    TreeBill.Trace (siteReserve j.z) (archiveReserve qs) [(k+m,opFee)] := by
  have before : TreeBill (siteReserve j.z) (archiveReserve ps) k opFee := by
    simpa using bill.sum
  have after_ : TreeBill (archiveReserve ps) (archiveReserve qs) m 0 := by
    simpa using TreeBill.weighted (b:=0) (by simpa using paid :
      m + archiveReserve qs ≤ archiveReserve ps + 0)
  exact .cons (by simpa using before.seq after_) (.nil _)

def scanIssue : TripleCode := .seq (primary (port 27)) scanTrim
  (.seq (primary (port 27)) submitBoth ((installBoth.bank R_tp).bank R_tp))

theorem scanIssue_runs {a b u v out : State} {extra : Bank} {k : ℕ}
    (cut : scanTrim.Runs (triple t y extra) (held u a b) k y.size)
    (emit : submitBoth.Runs (held u a b) (held v a b) 171 (u.size+4))
    (install : ((installBoth.bank R_tp).bank R_tp).Runs (held v a b) (held out a b) 79 v.size) :
    scanIssue.Runs (triple t y extra) (held out a b) (k+1+(171+1+79)) (y.size+4) :=
  (Routine.seq_runs _ cut ((Routine.seq_runs _ emit install).mono le_rfl
    (max_le le_rfl emit.output_size))).mono le_rfl
    (max_le (Nat.le_add_right ..) (Nat.add_le_add_right cut.output_size 4))

def scanBatch : TripleCode := .seq (primary (port 27)) scanIssue Contact.addBatch

theorem scanBatch_runs {a b u v : State} {extra : Bank} {k : ℕ}
    (one : scanIssue.Runs (triple t y extra) (held u a b) k (y.size+4))
    (two : Contact.addBatch.Runs (held u a b) (held v a b) 81 (u.size+5)) :
    scanBatch.Runs (triple t y extra) (held v a b) (k+1+81) (y.size+9) := by
  have size : u.size ≤ y.size+4 := one.output_size
  exact (Routine.seq_runs _ one two).mono le_rfl (by omega)

def scanRoute : TripleCode :=
  ifEq (primary (port 0)) (primary (slot (arg 8))) (.skip _ _)
    (ifEq (middle (port 14)) (primary (slot (arg 9))) (pushNormal.bank R_tp) scanBatch)

def scanRound : TripleCode := .seq (primary (port 27)) (forwardProbe.bank R_tp) scanRoute

variable {extra : Bank} {k m limit : ℕ} {out : Triple}

theorem main_get (i) : (triple t y extra).reg (primary i) = t.reg i :=
  (Banks.left_reg (twin t y).reg extra y.heap _).trans (Banks.left_reg ..)

theorem mid_get (i) : (triple t y extra).reg (middle i) = y.reg i :=
  (Banks.left_reg (twin t y).reg extra y.heap _).trans (Banks.right_reg ..)

theorem scan_park (eq : t.reg (port 0) = t.reg (slot (arg 8))) :
    scanRoute.Runs (triple t y extra) (triple t y extra) 1 (y.size+9) :=
  (ifEq_true (by rw [main_get,main_get,eq]) (Routine.skip_runs _)).mono le_rfl (max_le (Nat.le_add_right ..) (Nat.le_add_right ..))

theorem Fork.scan_route {inv : Bool} (fork : Fork s t j w g n i l r)
    (ne : t.reg (port 0) ≠ t.reg (slot (arg 8))) (bit : y.reg (port 14) = Shadow.bit inv)
    (go : (if inv then scanBatch else pushNormal.bank R_tp).Runs (triple t y extra) out k (y.size+9)) :
    scanRoute.Runs (triple t y extra) out (k+2) (y.size+9) := by
  obtain ⟨_,bank,keep,_⟩ := fork
  have zero : t.reg (slot (arg 9)) = .nil := by
    change saved t (arg 9) = _
    rw [keep,bank];exact Function.update_self ..
  have diff : (triple t y extra).reg (primary (port 0)) ≠
      (triple t y extra).reg (primary (slot (arg 8))) := by rwa [main_get,main_get]
  have test : (triple t y extra).reg (middle (port 14)) =
      (triple t y extra).reg (primary (slot (arg 9))) ↔ inv = false := by
    rw [main_get,mid_get,bit,zero];cases inv <;> decide
  unfold scanRoute
  cases inv
  · exact (ifEq_false diff (ifEq_true (test.mpr rfl) go)).mono le_rfl
      (max_le (Nat.le_add_right ..) (max_le (Nat.le_add_right ..) le_rfl))
  exact (ifEq_false diff (ifEq_false (mt test.mp (by decide)) go)).mono le_rfl
    (max_le (Nat.le_add_right ..) (max_le (Nat.le_add_right ..) le_rfl))

theorem scan_round {a : Bank}
    (go : forwardProbe.Runs (Banks.store s.reg a s.heap) (twin t y) k limit)
    (step : scanRoute.Runs (triple t y extra) out m (y.size+9)) :
    scanRound.Runs ((Banks.store s.reg a s.heap).extend extra) out (k+1+m) (limit+9) :=
  (Routine.seq_runs _ (forwardProbe.bank_runs extra go) step).mono le_rfl
    (max_le (Nat.le_add_right ..) (Nat.add_le_add_right go.output_size 9))

end DCH.Unified.Merger.TwoPhaseEngine.Refine
