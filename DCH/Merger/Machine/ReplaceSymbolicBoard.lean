module

public import DCH.Merger.Machine.ReplaceSymbolicFields

public import DCH.Machine.RegisterMap
import Mathlib.Tactic

/-! Use the same argument registers at every decision node. A shift of the scratch space leaves the operand registers fixed. One separate register carries zero or the final answer. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace
open PointerMachine FingerTree.Code SourceSplice SharedHandle SharedHandle.Alignment SharedHandle.Creation BridgeCode TwoSource
open BridgeCode.Capture BridgeCode.RepairBatch BridgeCode.RayScan BridgeCode.CertificateDifference Overlay
open FiniteQueue (Ticket)
open CertificateEventDelta EqualityIndex Historical GuardIndex LostEquality Publish
open WorkingGuard Reestablish
open Cslib.Algorithms.Lean CreateShortcuts ReverseJobs
open ReversePatch
open scoped Classical


variable {I : Inputs} {d : Bool} {p lo hi : Point} {L : List Point}
local notation "J" => I.replace d p L
local notation "S" => List.toFinset (Inputs.side I (!d))
local notation "V" => List.toFinset (Inputs.side I d)
local notation "T" => List.toFinset (Inputs.side J d)


namespace Direct.Symbolic
open Filter
open Specialized (Setting)
open Labelled (Manager)
variable {Y : Inputs}

namespace Online
open Perturb.Fixed
variable {s : Setting} {A : Finset Point}

open Tie (Boundary Level PairForm)
open Perturb (HasSign)
variable {N : ℕ}

open Tie (Field Kind Payload)
variable {M : ℕ}

open Perturb.Sparse.Physical.Template (Binding)
open Perturb.Sparse.Physical (encode)
variable {F A : ℕ} (P : MvPolynomial (Fin M × Bool) ℝ)

namespace Board
open RegisterMap
variable {W k : ℕ}


abbrev width (W M : ℕ) := W+1+M
def zero (W M : ℕ) : Fin (width W M) := ⟨0,by unfold width;omega⟩

def shift (M : ℕ) (h : k≤W) : Fin (k+M) ↪ Fin (width W M) where
  toFun i := ⟨W+1-k+i.val,by unfold width;omega⟩
  inj' i j eq := Fin.ext (Nat.add_left_cancel (congrArg Fin.val eq))

theorem offset (h : k≤W) (i : Fin M) :
    shift M h (Fin.natAdd k i)=Fin.natAdd (W+1) i := by
  apply Fin.ext
  change W+1-k+(k+i.val)=(W+1)+i.val
  omega

theorem distinct (h : k≤W) (i : Fin (k+M)) : shift M h i≠zero W M := by
  intro e
  have eq : W+1-k+i.val=0 := congrArg Fin.val e
  omega

theorem arguments (h : k≤W) (m : PointerMachine.Store (width W M) F) :
    (RegisterMap.gather (shift M h) m).extra=m.extra := by
  funext i
  change m.reg (shift M h (Fin.natAdd k i))=_
  rw [offset]
  rfl

theorem preserve (h : k≤W) (m : PointerMachine.Store (width W M) F)
    (u : PointerMachine.Store (k+M) F) :
    (RegisterMap.store (shift M h) m.reg u).extra=u.extra ∧
      (RegisterMap.store (shift M h) m.reg u).reg (zero W M)=m.reg (zero W M) := by
  refine ⟨?_,RegisterMap.outside _ _ _ (distinct h)⟩
  funext i
  change RegisterMap.words (shift M h) m.reg u.reg (Fin.natAdd (W+1) i)=_
  rw [←offset h,RegisterMap.inside]
  rfl

theorem put_zero (m : PointerMachine.Store (width W M) F) (v : Word) :
    (m.put (zero W M) v).extra=m.extra := by
  funext i
  have ne : Fin.natAdd (W+1) i≠zero W M := by
    intro eq
    have h : W+1+i.val=0 := congrArg Fin.val eq
    omega
  exact Function.update_of_ne ne ..

end Board
end Online

end Direct.Symbolic

end DCH.Merger.Physical.PaperReplace
