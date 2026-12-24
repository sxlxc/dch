module
public import DCH.Unified.Merger.PhysMergerFinal.BackChain.RenewBanks
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.BackChain
open PointerMachine DisjointCore DisjointCoreBack MergerBands SpineBack
open BackPrep (backBank siteBank)
open TieBookWrapper (Heap Mem)
set_option maxRecDepth 2048

variable {s : Mem} (l : Preparation 6 false s)
  (r : Preparation 7 true ⟨s.reg,l.output.heap⟩)

def prepWork : ℕ := l.cost + 1 + r.cost + 1

def initialStore (src : Fin BackPrep.BackPrepWidth → Word) (regs : Fin R_core → Word)
    (bridge : Fin BridgeWidth → Word) (west east hull : Fin 32 → Word)
    (refresh : Fin R_refresh → Word) : Store BackChainWidth 10 :=
  backHalfStore l.work r.work src (backBank regs bridge blankRenew (siteBank west east) hull refresh)

theorem prepareBoth_runs (src : Fin BackPrep.BackPrepWidth → Word) (regs : Fin R_core → Word)
    (bridge : Fin BridgeWidth → Word) (west east hull : Fin 32 → Word) (refresh : Fin R_refresh → Word) :
    ∃ t, (Routine.seq ⟨0, by have := room; omega⟩
        (RegisterMap.program (RenewPrep.prepareRenew 6 false) (prepPorts false))
        (RegisterMap.program (RenewPrep.prepareRenew 7 true) (prepPorts true))).Runs
      (initialStore l r src regs bridge west east hull refresh) t (l.cost+1+r.cost)
      (s.size+l.plan.w.size+r.plan.w.size) ∧
      t.heap = r.output.heap ∧
      RegisterMap.gather loadPorts t =
        Banks.store src (backBank regs bridge (renewArgs l.plan r.plan) (siteBank west east) hull refresh)
          r.output.heap := by
  let slots := siteBank west east
  let dst := backBank regs bridge blankRenew slots hull refresh
  let s0 := initialStore l r src regs bridge west east hull refresh
  let s1 := RegisterMap.store (prepPorts false) s0.reg l.output
  let s2 := RegisterMap.store (prepPorts true) s1.reg r.output
  have initSlab (b : Bool) (i : Fin Slab.Width) : s0.reg (slabPorts b i) = .nil := by
    cases b
    · exact (initial_spine ..).trans (backBank_cut regs bridge blankRenew slots hull refresh _)
    · exact (initial_spine ..).trans (backBank_cut regs bridge blankRenew slots hull refresh _)
  have leftInput := gather_prep (s:=s0) (b:=false) l.work.reg
    (fun i => initial_work l.work r.work src dst false i) (initSlab false)
  have rightInput := gather_prep (s:=s1) (b:=true) r.work.reg
    (fun i => (prep_outside (b:=false) (s:=s0) (t:=l.output)
      (fun j => work_ne_work (by decide) j i)
      (fun _ e => work_ne_spine true i _ e.symm)).trans (initial_work l.work r.work src dst true i))
    (fun i => (prep_keeps_slab (s:=s0) (t:=l.output) (by decide : false ≠ true) i).trans (initSlab true i))
  have left := embed_runs _ leftInput l.spec.1
  have right := embed_runs _ rightInput r.spec.1
  have size := l.spec.1.output_size
  change l.output.size ≤ s.size+l.w.size at size
  refine ⟨s2,(Routine.seq_runs _ left right).mono le_rfl ?_,rfl,?_⟩
  · rw [l.spec.2.2.1,r.spec.2.2.1]
    change max (s.size+l.w.size) (l.output.size+r.w.size) ≤ _
    omega
  apply gather_load
  · intro i
    exact (prep_keeps_source (s:=s1) (t:=r.output) i).trans
      ((prep_keeps_source (s:=s0) (t:=l.output) i).trans (initial_source ..))
  intro i
  by_cases mem : ∃ j, cutPorts j = i
  · obtain ⟨j,rfl⟩ := mem
    rw [backBank_cut]
    refine Fin.addCases (m:=Slab.Width) (n:=Slab.Width) (fun k => ?_) (fun k => ?_) j
    · change s2.reg (slabPorts false k) = _
      exact (prep_keeps_slab (s:=s1) (t:=r.output) (by decide : true ≠ false) k).trans
        ((prep_slab_word (s:=s0) (t:=l.output) k).trans ((l.arg k).trans (Banks.left_reg ..).symm))
    · change s2.reg (slabPorts true k) = _
      exact (prep_slab_word (s:=s1) (t:=r.output) k).trans ((r.arg k).trans (Banks.right_reg ..).symm)
  have off (j : Fin CutWidth) := fun e : cutPorts j = i => mem ⟨j,e⟩
  rw [backBank_update, RegisterMap.outside _ _ _ off]
  exact (prep_keeps_spine (s:=s1) (t:=r.output) off).trans
    ((prep_keeps_spine (s:=s0) (t:=l.output) off).trans (initial_spine ..))

end DCH.Unified.Merger.PhysMergerFinal.BackChain
