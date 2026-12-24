module
public import DCH.Unified.Merger.PhysMergerFinal.BackChain.Prep
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.BackChain
open PointerMachine DisjointCore DisjointCoreBack MergerBands SpineBack
open BackPrep (backBank storeReg)
open TieBookWrapper (Heap)
set_option maxRecDepth 2048

/-- The loader input before either producer has written its slab. -/
def blankRenew : Fin CutWidth → Word := fun _ => .nil

theorem backBank_cut (regs : Fin R_core → Word) (br : Fin BridgeWidth → Word)
    (c : Fin CutWidth → Word) (z : Fin 64 → Word) (h : Fin 32 → Word)
    (v : Fin R_refresh → Word) (i : Fin CutWidth) :
    backBank regs br c z h v (cutPorts i) = c i := by
  exact (Banks.left_reg ..).trans ((Banks.right_reg ..).trans
    ((Banks.left_reg ..).trans ((Banks.left_reg ..).trans (Banks.right_reg ..))))

theorem backBank_update (regs : Fin R_core → Word) (br : Fin BridgeWidth → Word)
    (c : Fin CutWidth → Word) (z : Fin 64 → Word) (h : Fin 32 → Word)
    (v : Fin R_refresh → Word) :
    backBank regs br c z h v =
      RegisterMap.words cutPorts (backBank regs br blankRenew z h v) c := by
  funext i
  by_cases mem : ∃ j, cutPorts j = i
  · obtain ⟨j,rfl⟩ := mem
    rw [RegisterMap.inside, backBank_cut]
  rw [RegisterMap.outside _ _ _ (fun j e => mem ⟨j,e⟩)]
  refine Fin.addCases (m:=R_back) (n:=R_refresh) (fun j bad => ?_) (fun j _ => ?_) i mem
  · refine Fin.addCases (m:=R_core) (n:=Total) (fun k _ => ?_) (fun k bad => ?_) j bad
    · apply Eq.trans (b := regs k)
      · exact (Banks.left_reg ..).trans (Banks.left_reg ..)
      · exact ((Banks.left_reg ..).trans (Banks.left_reg ..)).symm
    · refine Fin.addCases (m:=StageWidth) (n:=32) (fun l bad => ?_) (fun l _ => ?_) k bad
      · refine Fin.addCases (m:=BridgeWidth+CutWidth) (n:=64) (fun m bad => ?_) (fun m _ => ?_) l bad
        · refine Fin.addCases (m:=BridgeWidth) (n:=CutWidth) (fun n _ => ?_) (fun n bad => ?_) m bad
          · apply Eq.trans (b := br n)
            · exact (Banks.left_reg ..).trans ((Banks.right_reg ..).trans
                ((Banks.left_reg ..).trans ((Banks.left_reg ..).trans (Banks.left_reg ..))))
            · exact ((Banks.left_reg ..).trans ((Banks.right_reg ..).trans
                ((Banks.left_reg ..).trans ((Banks.left_reg ..).trans (Banks.left_reg ..))))).symm
          · exact (bad ⟨n,rfl⟩).elim
        · apply Eq.trans (b := z m)
          · exact (Banks.left_reg ..).trans ((Banks.right_reg ..).trans
              ((Banks.left_reg ..).trans (Banks.right_reg ..)))
          · exact ((Banks.left_reg ..).trans ((Banks.right_reg ..).trans
              ((Banks.left_reg ..).trans (Banks.right_reg ..)))).symm
      · apply Eq.trans (b := h l)
        · exact (Banks.left_reg ..).trans ((Banks.right_reg ..).trans (Banks.right_reg ..))
        · exact ((Banks.left_reg ..).trans ((Banks.right_reg ..).trans (Banks.right_reg ..))).symm
  · exact (Banks.right_reg ..).trans (Banks.right_reg ..).symm

theorem prep_slab_word {b : Bool} {s : Store BackChainWidth 10} {t : Store RenewPrep.PrepWidth 10}
    (i : Fin Slab.Width) :
    (RegisterMap.store (prepPorts b) s.reg t).reg (slabPorts b i) = t.reg (RenewPrep.outputPort i) := by
  rw [← prep_slab]
  exact RegisterMap.inside ..

theorem prep_keeps_source {b : Bool} {s : Store BackChainWidth 10}
    {t : Store RenewPrep.PrepWidth 10} (i : Fin BackPrep.BackPrepWidth) :
    (RegisterMap.store (prepPorts b) s.reg t).reg (sourcePorts i) = s.reg (sourcePorts i) :=
  prep_outside (fun j => work_ne_source b j i) (fun _ e => source_ne_spine i _ e.symm)

theorem prep_keeps_slab {a b : Bool} (ne : a ≠ b) {s : Store BackChainWidth 10}
    {t : Store RenewPrep.PrepWidth 10} (i : Fin Slab.Width) :
    (RegisterMap.store (prepPorts a) s.reg t).reg (slabPorts b i) = s.reg (slabPorts b i) :=
  prep_outside (fun j => work_ne_spine a j _) (fun j => slab_ne_slab ne j i)

theorem prep_keeps_spine {b : Bool} {s : Store BackChainWidth 10}
    {t : Store RenewPrep.PrepWidth 10} {i : Fin R_spine_back} (off : ∀ j, cutPorts j ≠ i) :
    (RegisterMap.store (prepPorts b) s.reg t).reg (spinePorts i) = s.reg (spinePorts i) := by
  apply prep_outside (fun j => work_ne_spine b j i)
  intro j eq
  cases b
  · exact off (Fin.castAdd Slab.Width j) (spinePorts.injective eq)
  · exact off (Banks.right Slab.Width Slab.Width j) (spinePorts.injective eq)

end DCH.Unified.Merger.PhysMergerFinal.BackChain
