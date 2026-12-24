module
public import DCH.Unified.Merger.PhysMergerFinal.BackChain.PrepareBoth
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.BackChain
open PointerMachine DCH.Merger DisjointCore DisjointCoreBack MergerBands SpineBack SpineCore
open BackPrep (FreshSites loadBackBanksCost)
open DCH.JoinDelete.Physical (Directory)
open TieBookWrapper (Heap Mem Name delivered)
set_option maxRecDepth 2048
set_option maxHeartbeats 800000

/-- Include the jump from the loader to the back routine. The two preceding
jumps are included in `prepWork`. -/
def loadWork := loadBackBanksCost + 1

theorem prepLoad_linear {s : Mem} (l : Preparation 6 false s)
    (r : Preparation 7 true ⟨s.reg,l.output.heap⟩) :
    prepWork l r + loadWork ≤
      163 + loadBackBanksCost + 32*(l.plan.w.size+r.plan.w.size) +
        5*(l.plan.old.length+r.plan.old.length) := by
  have left := l.cost_linear
  have right := r.cost_linear
  unfold prepWork loadWork
  omega

theorem prepLoad_linear_inputs {s : Mem} (l : Preparation 6 false s)
    (r : Preparation 7 true ⟨s.reg,l.output.heap⟩) :
    prepWork l r + loadWork ≤ 3 + loadBackBanksCost +
      80 * (2+l.vs.length+r.vs.length+l.w.markers.length+r.w.markers.length+
        (l.cs++l.kept).length+(r.cs++r.kept).length+l.w.gaps.length+r.w.gaps.length) := by
  have left := l.cost_linear_inputs
  have right := r.cost_linear_inputs
  unfold prepWork loadWork
  omega

def legacyLoadWork := BackPrep.Legacy.loadBackBanksCost + 1

theorem legacyPrepLoad_linear {s : Mem} (l : Preparation 6 false s)
    (r : Preparation 7 true ⟨s.reg,l.output.heap⟩) :
    prepWork l r + legacyLoadWork ≤
      163 + BackPrep.Legacy.loadBackBanksCost + 32*(l.plan.w.size+r.plan.w.size) +
        5*(l.plan.old.length+r.plan.old.length) := by
  have left := l.cost_linear
  have right := r.cost_linear
  unfold prepWork legacyLoadWork
  omega

variable {d : Directory} {root : ℕ} {I J : Inputs} {K G : Finset Point}
  {side flip : Bool} {q : Point} {L : List Point} {u u' : Name} {p : Plan}
  {k workFront workTP : ℕ} {f : Heap} {w : SpineBack.Window}

theorem backHalf_runs {s0 : Mem} (l : Preparation 6 false s0)
    (r : Preparation 7 true ⟨s0.reg,l.output.heap⟩)
    (left : l.plan = p.left) (right : r.plan = p.right)
    (west : FreshSites p.west) (east : FreshSites p.east)
    (wl : west.Ready r.output.heap) (er : east.Ready (west.link r.output.heap))
    (staged : BackPrep.siteLinkHeap west east r.output.heap = p.start.heap)
    (a : SpineBackInput d root I K side q L J G flip u u' k workFront workTP p f w)
    (regs : Fin R_core → Word) (bridge : Fin BridgeWidth → Word)
    (wlRegs erRegs hull : Fin 32 → Word) (refresh : Fin R_refresh → Word) :
    ∃ (t : Store BackChainWidth 10) (k' : ℕ) (h' : Heap) (workBack : ℕ),
      (backHalfRoutine flip).Runs
        (initialStore l r (BackPrep.Legacy.sourcePorts p w a.saved west east) regs bridge wlRegs erRegs hull refresh)
        t (prepWork l r + legacyLoadWork + workBack)
        (max (s0.size+p.left.w.size+p.right.w.size) (p.size+(delivered I J q).length)) ∧
      t.reg ⟨9,by have := room; omega⟩ = .ptr root ∧ SpineCoreRep d root J G u' k' h' ∧
      Output flip d I J G q u' t.heap h' f (t.reg ⟨0,by have := room; omega⟩) ∧
      (∀ z ∈ I.visible, z ≠ q → u' z = u z) ∧
      workFront+workTP+workBack+k' ≤ k+C_back*units I J L ∧
      prepWork l r + legacyLoadWork ≤
        163+BackPrep.Legacy.loadBackBanksCost+32*(p.left.w.size+p.right.w.size)+
          5*(p.left.old.length+p.right.old.length) := by
  obtain ⟨s2,prep,h2,input⟩ := prepareBoth_runs l r (BackPrep.Legacy.sourcePorts p w a.saved west east)
    regs bridge wlRegs erRegs hull refresh
  rw [left,right] at prep input
  obtain ⟨tLoad,load,gather,_⟩ :=
    BackPrep.Legacy.loadBackBanks_runs (west:=west) (east:=east) a wl er staged regs bridge wlRegs erRegs hull refresh rfl
  obtain ⟨tBack,k',h',workBack,back,rootWord,rep,out,stable,paid⟩ := backBound a regs
  rw [← gather] at back
  have next := embed_runs _ input (BackPrep.Legacy.loadThenBack_runs load back)
  let t := RegisterMap.store loadPorts s2.reg (RegisterMap.store BackPrep.backPorts tLoad.reg tBack)
  have port (i : Fin R_spine_back) : t.reg (spinePorts i) = tBack.reg i := by
    rw [← load_back]
    exact (RegisterMap.inside ..).trans (RegisterMap.inside ..)
  have n : r.output.size ≤ s0.size+p.left.w.size+p.right.w.size := by
    change r.output.heap.keys.card ≤ _
    rw [← h2]
    exact prep.output_size
  refine ⟨t,k',h',workBack,?_,(port _).trans rootWord,rep,?_,stable,paid,?_⟩
  · exact (Routine.seq_runs _ prep next).mono
      (by unfold prepWork legacyLoadWork; omega) (by
        change max (s0.size+p.left.w.size+p.right.w.size)
          (max r.output.size (p.size+(delivered I J q).length)) ≤ _
        omega)
  · have ret : t.reg ⟨0,by have := room; omega⟩ = tBack.reg ⟨0,by have := SpineBack.room; omega⟩ :=
      port ⟨0,by have := SpineBack.room; omega⟩
    change Output flip d I J G q u' tBack.heap h' f (t.reg ⟨0,by have := room; omega⟩)
    rw [ret]
    exact out
  simpa only [left,right] using legacyPrepLoad_linear l r

#print axioms backHalf_runs

end DCH.Unified.Merger.PhysMergerFinal.BackChain
