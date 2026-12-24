module

public import DCH.Unified.Merger.PhysMergerImpl.Update
public import DCH.Unified.Merger.MergerBands.Prepare
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerImpl
open PointerMachine HeapFrame DCH.Merger DCH.Merger.Physical DCH.Unified.JoinDelete
open DCH.JoinDelete.Physical (Directory)
open CertRefine PerturbCmp Filter
open FingerTree24Mut (Step)
open scoped Classical

namespace Repair
open MergerBands SymbolicBridgeSearch PointerBridgeSearch
open MergerBands.Update (Edit Query Applied Contact)
open SymbolicApply (ApplyRegs applyLinearConst applyShortcutsRoutine applyShortcutsRoutine_sound)
open SymbolicCreate (CreateRegs)

open SymbolicApply (applyPatchHeadReg)

abbrev Ports := BanksCount + 16
def headPort : Fin Ports := Fin.castAdd 16 (Fin.castAdd Renew.Regs
  (Fin.castAdd PtrRegs applyPatchHeadReg))

def packed (a : Fin ApplyRegs → Word) (b : Fin PtrRegs → Word)
    (v m c : Renew.Port) (d : Fin SymbolicCreate.CreateRegs → Word)
    (report : Renew.Port) (h : Rows 10) : Store Ports 10 :=
  Banks.store (file a b v m c d h).reg report h

theorem setHead (a : Fin ApplyRegs → Word) (b : Fin PtrRegs → Word)
    (v m c : Renew.Port) (d : Fin SymbolicCreate.CreateRegs → Word)
    (report : Renew.Port) (h : Rows 10) (w : Word) :
    (packed a b v m c d report h).put headPort w =
      packed (Function.update a applyPatchHeadReg w) b v m c d report h := by
  unfold packed file headPort
  rw [Banks.put_left]
  have mid := congrArg Store.reg (Banks.put_left (Banks.store a b h).reg
    (Renew.args v m c d h).reg h (Fin.castAdd PtrRegs applyPatchHeadReg) w)
  have inner := congrArg Store.reg (Banks.put_left a b h applyPatchHeadReg w)
  change Function.update (Banks.store a b h).reg (Fin.castAdd PtrRegs applyPatchHeadReg) w =
    (Banks.store (Function.update a applyPatchHeadReg w) b h).reg at inner
  rw [inner] at mid
  exact congrArg (fun f => Banks.store f report h) mid


end Repair

end DCH.Unified.Merger.PhysMergerImpl
