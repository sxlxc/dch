module
public import DCH.Unified.Merger.PhysMergerFinal.BackPrep.WindowEnds
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.BackPrep
open PointerMachine DCH.Unified.JoinDelete DisjointCore DisjointCoreWindow MergerBands
open SpineBack SpineCore
open TieBookWrapper (Heap)

private theorem windowRoute_spec (w : Window) (s : ArchivePath.State)
    (saved : WindowSaved w s) (d : Fin R_refresh → Word) :
    routed windowRoute (windowPorts w s) d = Selective.args w := by
  funext i
  simp only [Selective.args]
  refine Fin.addCases (m := WipeWidth) (n := FirstWidth+PinWidth) ?_ ?_ i
  · intro j
    simp only [routed,windowRoute,Fin.addCases_left,Function.comp_apply,Option.map_some,
      Option.getD_some,Banks.left_reg,Wipe.inputs]
    refine Fin.addCases (m := 16) (n := 16) ?_ ?_ j
    all_goals
      intro k
      simp only [wipePairRoute,Fin.addCases_left,Fin.addCases_right,Banks.left_reg,rightReg]
      fin_cases k <;> simp [wipeRoute,Source.first,Source.value,windowPorts,lanePorts,Wipe.args,
        firstWord,←firstWord_wipe]
      all_goals rfl
  · intro j
    rw [show Fin.natAdd WipeWidth j = Banks.right WipeWidth (FirstWidth+PinWidth) j from rfl,
      Banks.right_reg]
    simp only [routed,windowRoute,show Banks.right WipeWidth (FirstWidth+PinWidth) j =
      Fin.natAdd WipeWidth j from rfl,Fin.addCases_right,Function.comp_apply,Option.map_some,Option.getD_some]
    refine Fin.addCases (m := FirstWidth) (n := PinWidth) ?_ ?_ j
    · intro k
      simp only [refreshRoute,Fin.addCases_left,Banks.left_reg,Window.firstArgs]
      refine Fin.addCases (m := (16+16)+16) (n := 16+16) ?_ ?_ k
      · intro l
        simp only [firstRoute,Fin.addCases_left,Banks.left_reg]
        refine Fin.addCases (m := 16+16) (n := 16) ?_ ?_ l
        · intro m
          simp only [publishRoute,Fin.addCases_left,Banks.left_reg,spliceArgs]
          refine Fin.addCases (m := 16) (n := 16) ?_ ?_ m
          all_goals
            intro n
            simp only [spliceRoute,Fin.addCases_left,Fin.addCases_right,Banks.left_reg,rightReg]
            fin_cases n <;> simp [dirArgs,forwardRoute,reverseRoute,windowPorts,saved.after_,
              saved.before,Source.first,Source.value,front,List.head?_append,firstWord]
        · intro m
          rw [show Fin.natAdd (16+16) m = Banks.right (16+16) 16 m from rfl,Banks.right_reg]
          simp only [publishRoute,show Banks.right (16+16) 16 m = Fin.natAdd (16+16) m from rfl,
            Fin.addCases_right]
          fin_cases m <;> simp [ownerRoute,SpineBack.ownerArgs,bandHead,Source.first,Source.value,
            windowPorts,saved.after_,saved.before,windowBandHead,windowBandStop,firstWord]
          all_goals rfl
      · intro l
        simp only [firstRoute,Fin.addCases_right,rightReg,cutInputs]
        refine Fin.addCases (m := 16) (n := 16) ?_ ?_ l
        all_goals
          intro m
          simp only [cutPairRoute,Fin.addCases_left,Fin.addCases_right,Banks.left_reg,rightReg]
          fin_cases m <;> rfl
    · intro k
      simp only [refreshRoute,Fin.addCases_right,rightReg,Selective.pair]
      refine Fin.addCases (m := 35) (n := 35) ?_ ?_ k
      all_goals
        intro m
        simp only [pinPairRoute,Fin.addCases_left,Fin.addCases_right,Banks.left_reg,rightReg]
        fin_cases m <;> simp [pinRoute,Selective.lane,Source.first,Source.value,windowPorts,
          lanePorts,saved.after_,SpineCore.Init.ptr,Window.right,Window.fresh,front,List.head?_append,
          firstWord]

theorem windowRoute_saved (w : Window) (s : ArchivePath.State) (saved : WindowSaved w s)
    (d : Fin R_refresh → Word) : routed windowRoute (windowPorts w s) d = Selective.fromSaved w s := by
  have before : s.reg 7 = Selective.args w 34 := saved.before
  have after_ : s.reg 6 = Selective.args w 50 := by
    rw [saved.after_]
    change front w.right = optPtr w.right.reverse.getLast?
    simp [front]
  rw [Selective.fromSaved,before,after_,Function.update_eq_self,Function.update_eq_self]
  exact windowRoute_spec w s saved d

theorem prepWindow_runs (w : Window) (s : ArchivePath.State) (saved : WindowSaved w s)
    (d : Fin R_refresh → Word) (h : Heap) :
    prepWindowRoutine.Runs (Banks.store (windowPorts w s) d h)
      (Banks.store (windowPorts w s) (Selective.fromSaved w s) h) (routeCost 5 windowRoute) h.keys.card := by
  simpa only [prepWindowRoutine,windowRoute_saved w s saved] using
    route_runs 5 windowRoute (windowPorts w s) d h rfl

end DCH.Unified.Merger.PhysMergerFinal.BackPrep
