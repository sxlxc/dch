module
public import DCH.Unified.Merger.TwoPhaseEngine.ContactBoth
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
abbrev Triple := Store ((R_tp+R_tp)+R_tp) 10
abbrev TripleCode := Routine ((R_tp+R_tp)+R_tp) 10

def primary (i : Fin R_tp) := Fin.castAdd R_tp (Fin.castAdd R_tp i)
def middle (i : Fin R_tp) := Fin.castAdd R_tp (Banks.right R_tp R_tp i)

def triple (t y : State) (b : Bank) : Triple := (twin t y).extend b

def rear : Fin (R_tp+R_tp) ↪ Fin ((R_tp+R_tp)+R_tp) :=
  ⟨fun i => ⟨R_tp+i.val,by omega⟩,fun _ _ h => Fin.ext (Nat.add_left_cancel (congrArg Fin.val h))⟩

def scanned (t a b : State) : Triple := (Banks.store t.reg a.reg b.heap).extend b.reg

theorem rear_runs {a b : State} {extra : Bank} {cost : ℕ}
    (find : Contact.pair.Runs (Banks.store y.reg extra y.heap) (twin a b) cost y.size) :
    (RegisterMap.program Contact.pair rear).Runs (triple t y extra) (scanned t a b) cost y.size := by
  have last (i : Fin R_tp) : rear (Banks.right R_tp R_tp i) = Banks.right (R_tp+R_tp) R_tp i :=
    Fin.ext (Nat.add_assoc R_tp R_tp i.val).symm
  have first (i : Fin R_tp) : rear (Fin.castAdd R_tp i) =
      Fin.castAdd R_tp (Banks.right R_tp R_tp i) := rfl
  let v := triple t y extra
  have mid : RegisterMap.gather rear v = Banks.store y.reg extra y.heap := by
    suffices eq : v.reg ∘ rear = (Banks.store y.reg extra y.heap).reg by
      exact congrArg (fun reg => (⟨reg,y.heap⟩ : Twin)) eq
    funext k
    refine Fin.addCases (fun i => ?_) (fun i => ?_) k
    · rw [Function.comp_apply,first,Banks.left_reg]
      exact (Banks.left_reg (twin t y).reg extra y.heap _).trans (Banks.right_reg ..)
    change v.reg (rear (Banks.right R_tp R_tp i)) = _
    rw [last]
    exact (Banks.right_reg ..).trans (Banks.right_reg ..).symm
  have run := RegisterMap.runs Contact.pair rear v.reg find
  rw [←mid,RegisterMap.store_gather] at run
  have eq : RegisterMap.store rear v.reg (twin a b) = scanned t a b := by
    suffices regs : RegisterMap.words rear v.reg (twin a b).reg = (scanned t a b).reg by
      exact congrArg (fun reg => (⟨reg,b.heap⟩ : Triple)) regs
    funext k
    refine Fin.addCases (fun i => ?_) (fun i => ?_) k
    · refine Fin.addCases (fun j => ?_) (fun j => ?_) i
      · have off (z) : rear z ≠ Fin.castAdd R_tp (Fin.castAdd R_tp j) := by
          intro e
          have h := congrArg Fin.val e
          change R_tp + z.val = j.val at h
          omega
        rw [RegisterMap.outside _ _ _ off]
        exact ((Banks.left_reg (twin t y).reg extra y.heap _).trans (Banks.left_reg ..)).trans
          ((Banks.left_reg (Banks.store t.reg a.reg b.heap).reg b.reg b.heap _).trans
            (Banks.left_reg ..)).symm
      have h := RegisterMap.inside rear v.reg (twin a b).reg (Fin.castAdd R_tp j)
      exact h.trans ((Banks.left_reg ..).trans
        ((Banks.left_reg (Banks.store t.reg a.reg b.heap).reg b.reg b.heap _).trans
          (Banks.right_reg ..)).symm)
    have h := RegisterMap.inside rear v.reg (twin a b).reg (Banks.right R_tp R_tp i)
    rw [last] at h
    exact h.trans ((Banks.right_reg ..).trans (Banks.right_reg ..).symm)
  rwa [eq] at run

def scanInverted : TripleCode := .seq (Fin.castAdd R_tp (Fin.castAdd R_tp (port 27)))
  (loadInversion.bank R_tp) (RegisterMap.program Contact.pair rear)


theorem scanInverted_runs {a b z : State} {extra : Bank} {cost : ℕ}
    (load : (loadFaces.toRoutine (port 27)).Runs y z 9 y.size)
    (find : Contact.pair.Runs (Banks.store z.reg extra z.heap) (twin a b) cost z.size) :
    scanInverted.Runs (triple t y extra) (scanned t a b) (10+cost) y.size := by
  have first : loadInversion.Runs (twin t y) (twin t z) 9 y.size := Banks.right_runs load
  have second := rear_runs (t:=t) find
  exact (Routine.seq_runs _ (loadInversion.bank_runs extra first) second).mono
    le_rfl (max_le le_rfl load.output_size)

end DCH.Unified.Merger.TwoPhaseEngine.Refine
