module
public import DCH.Unified.Merger.PhysMergerFinal.RenewPrep
public import DCH.Unified.Merger.PhysMergerFinal.BackPrep
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.BackChain
open PointerMachine DisjointCore DisjointCoreBack MergerBands SpineBack
open BackPrep (BackPrepWidth LoadWidth)
open RenewPrep (WorkWidth PrepWidth)
open TieBookWrapper (Heap)

set_option maxRecDepth 2048

abbrev BackChainWidth := R_spine_back + (BackPrepWidth + (WorkWidth + WorkWidth))

theorem coreWidth : R_core ≤ BackChainWidth := by
  exact (Nat.le_add_right R_core Total).trans
    ((Nat.le_add_right R_back R_refresh).trans (Nat.le_add_right ..))

theorem room : 10 ≤ BackChainWidth := hregs.trans coreWidth

def spinePorts : Fin R_spine_back ↪ Fin BackChainWidth := Fin.castLEEmb (Nat.le_add_right ..)
def sourcePorts : Fin BackPrepWidth ↪ Fin BackChainWidth :=
  (Fin.castAddEmb (WorkWidth + WorkWidth)).trans (Banks.right R_spine_back _)

def workPorts (right : Bool) : Fin WorkWidth ↪ Fin BackChainWidth :=
  let e := if right then Banks.right WorkWidth WorkWidth else Fin.castAddEmb WorkWidth
  e.trans ((Banks.right BackPrepWidth _).trans (Banks.right R_spine_back _))

def cutPorts : Fin CutWidth ↪ Fin R_spine_back :=
  (Banks.right BridgeWidth CutWidth).trans (((Fin.castAddEmb 64).trans (Fin.castAddEmb 32)).trans
    ((Banks.right R_core Total).trans (Fin.castAddEmb R_refresh)))

def slabPorts (right : Bool) : Fin Slab.Width ↪ Fin BackChainWidth :=
  (if right then Banks.right Slab.Width Slab.Width else Fin.castAddEmb Slab.Width).trans
    (cutPorts.trans spinePorts)

private theorem work_offset (side : Bool) (i : Fin WorkWidth) :
    (workPorts side i).val = R_spine_back + (BackPrepWidth + (if side then WorkWidth else 0) + i.val) := by
  cases side
  · rfl
  · change R_spine_back + (BackPrepWidth + (WorkWidth + i.val)) = _
    simp only [↓reduceIte, Nat.add_assoc]
private theorem spine_offset (i : Fin R_spine_back) : (spinePorts i).val = i.val := rfl
private theorem source_offset (i : Fin BackPrepWidth) :
    (sourcePorts i).val = R_spine_back + i.val := rfl
private theorem slab_offset (side : Bool) (i : Fin Slab.Width) :
    (slabPorts side i).val = R_core + (BridgeWidth + (if side then Slab.Width else 0) + i.val) := by
  cases side
  · rfl
  · change R_core + (BridgeWidth + (Slab.Width + i.val)) = _
    simp only [↓reduceIte, Nat.add_assoc]
theorem work_ne_spine (b : Bool) (i : Fin WorkWidth) (j : Fin R_spine_back) :
    workPorts b i ≠ spinePorts j := by
  intro eq
  have h := congrArg Fin.val eq
  rw [work_offset,spine_offset] at h
  omega
theorem source_ne_spine (i : Fin BackPrepWidth) (j : Fin R_spine_back) :
    sourcePorts i ≠ spinePorts j := by
  intro eq
  have h := congrArg Fin.val eq
  rw [source_offset,spine_offset] at h
  omega
theorem work_ne_source (b : Bool) (i : Fin WorkWidth) (j : Fin BackPrepWidth) :
    workPorts b i ≠ sourcePorts j := by
  intro eq
  have h := congrArg Fin.val eq
  rw [work_offset,source_offset] at h
  omega
theorem work_ne_work {a b : Bool} (ne : a ≠ b) (i j : Fin WorkWidth) :
    workPorts a i ≠ workPorts b j := by
  intro eq
  have h := congrArg Fin.val eq
  rw [work_offset,work_offset] at h
  cases a <;> cases b <;> simp_all <;> omega
theorem slab_ne_slab {a b : Bool} (ne : a ≠ b) (i j : Fin Slab.Width) :
    slabPorts a i ≠ slabPorts b j := by
  intro eq
  have h := congrArg Fin.val eq
  rw [slab_offset,slab_offset] at h
  cases a <;> cases b <;> simp_all <;> omega

def prepPorts (b : Bool) : Fin PrepWidth ↪ Fin BackChainWidth :=
  ⟨Fin.addCases (workPorts b) (slabPorts b), by
    intro i j
    refine Fin.addCases (fun x => ?_) (fun x => ?_) i <;>
      refine Fin.addCases (fun y => ?_) (fun y => ?_) j <;>
      simp only [Fin.addCases_left, Fin.addCases_right]
    · exact fun e => congrArg (Fin.castAdd _) ((workPorts b).injective e)
    · exact fun e => (work_ne_spine b x _ e).elim
    · exact fun e => (work_ne_spine b y _ e.symm).elim
    · exact fun e => congrArg (Fin.natAdd _) ((slabPorts b).injective e)⟩

def loadPorts : Fin LoadWidth ↪ Fin BackChainWidth :=
  ⟨Fin.addCases sourcePorts spinePorts, by
    intro i j
    refine Fin.addCases (fun x => ?_) (fun x => ?_) i <;>
      refine Fin.addCases (fun y => ?_) (fun y => ?_) j <;>
      simp only [Fin.addCases_left, Fin.addCases_right]
    · exact fun e => congrArg (Fin.castAdd _) (sourcePorts.injective e)
    · exact fun e => (source_ne_spine x y e).elim
    · exact fun e => (source_ne_spine y x e.symm).elim
    · exact fun e => congrArg (Fin.natAdd _) (spinePorts.injective e)⟩
@[simp] theorem prep_work (b : Bool) (i : Fin WorkWidth) :
    prepPorts b (Fin.castAdd Slab.Width i) = workPorts b i := by simp [prepPorts]
@[simp] theorem prep_slab (b : Bool) (i : Fin Slab.Width) :
    prepPorts b (RenewPrep.outputPort i) = slabPorts b i := by
  change Fin.addCases (motive := fun _ => Fin BackChainWidth) (workPorts b) (slabPorts b) (Fin.natAdd WorkWidth i) = _
  rw [Fin.addCases_right]
@[simp] theorem load_source (i : Fin BackPrepWidth) :
    loadPorts (Fin.castAdd R_spine_back i) = sourcePorts i := by simp [loadPorts]
@[simp] theorem load_back (i : Fin R_spine_back) :
    loadPorts (BackPrep.backPorts i) = spinePorts i := by
  change Fin.addCases (motive := fun _ => Fin BackChainWidth) sourcePorts spinePorts (Fin.natAdd BackPrepWidth i) = _
  rw [Fin.addCases_right]

end DCH.Unified.Merger.PhysMergerFinal.BackChain
