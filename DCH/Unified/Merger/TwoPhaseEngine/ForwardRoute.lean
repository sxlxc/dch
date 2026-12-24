module
public import DCH.Unified.Merger.TwoPhaseEngine.ForwardLoad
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

abbrev Twin := Store (R_tp+R_tp) 10
abbrev TwinCode := Routine (R_tp+R_tp) 10
def twin (t y : State) := Banks.store t.reg y.reg y.heap

def loadInversion : TwinCode :=
  RegisterMap.program (loadFaces.toRoutine (port 27)) (Banks.right R_tp R_tp)

def forwardRoute : TwinCode :=
  ifEq (Fin.castAdd R_tp (port 0)) (Fin.castAdd R_tp (slot (arg 8))) (.skip _ _)
    (ifEq (Banks.right R_tp R_tp (port 14)) (Fin.castAdd R_tp (slot (arg 9)))
      pushNormal loadInversion)

def forwardRound : TwinCode := .seq (Fin.castAdd R_tp (port 27)) forwardProbe forwardRoute

theorem route_park (eq : t.reg (port 0) = t.reg (slot (arg 8))) :
    forwardRoute.Runs (twin t y) (twin t y) 1 y.size :=
  (ifEq_true (by simp [twin,eq]) (Routine.skip_runs _)).mono le_rfl (max_le le_rfl le_rfl)

theorem Fork.route {inv : Bool} {out : Twin} {k : ℕ} (fork : Fork s t j w g n i l r)
    (ne : t.reg (port 0) ≠ t.reg (slot (arg 8))) (bit : y.reg (port 14) = Shadow.bit inv)
    (go : (if inv then loadInversion else pushNormal).Runs (twin t y) out k y.size) :
    forwardRoute.Runs (twin t y) out (k+2) y.size := by
  obtain ⟨_,bank,keep,_⟩ := fork
  have zero : t.reg (slot (arg 9)) = .nil := by
    change saved t (arg 9) = _
    rw [keep,bank];exact Function.update_self ..
  have diff : (twin t y).reg (Fin.castAdd R_tp (port 0)) ≠
      (twin t y).reg (Fin.castAdd R_tp (slot (arg 8))) := by simp [twin,ne]
  have test : (twin t y).reg (Banks.right R_tp R_tp (port 14)) =
      (twin t y).reg (Fin.castAdd R_tp (slot (arg 9))) ↔ inv = false := by
    cases inv <;> simp [twin,zero,bit,Shadow.bit]
  unfold forwardRoute
  cases inv
  · exact (ifEq_false diff (ifEq_true (test.mpr rfl) go)).mono le_rfl
      (max_le le_rfl (max_le le_rfl le_rfl))
  exact (ifEq_false diff (ifEq_false (mt test.mp (by decide)) go)).mono le_rfl
    (max_le le_rfl (max_le le_rfl le_rfl))

theorem forward_round {a : Fin R_tp → Word} {out : Twin} {k m limit : ℕ}
    (go : forwardProbe.Runs (Banks.store s.reg a s.heap) (twin t y) k limit)
    (step : forwardRoute.Runs (twin t y) out m y.size) :
    forwardRound.Runs (Banks.store s.reg a s.heap) out (k+1+m) limit :=
  (Routine.seq_runs _ go step).mono le_rfl (max_le le_rfl go.output_size)

end DCH.Unified.Merger.TwoPhaseEngine.Refine
