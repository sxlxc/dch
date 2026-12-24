module
public import DCH.Unified.Merger.TwoPhaseEngine.MarkedStage
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.TwoPhaseEngine
open PointerMachine HeapFrame DCH.Merger
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open TieBookWrapper (Heap Row Split Name)
open DCH.JoinDelete.Physical (Directory)
open PerturbCmp PhysMergerStep Historical Overlay Filter
open scoped Classical

variable {S T : Finset Point} {H L : Finset Shortcut} {tab : CandidateTable T}
  {blocks : List (HeldSegment S L tab)} {raw : List (SiteBand S T H)}
  {x : Data} {J : Inputs} {G : Finset Point} {τ : Params} {b : Bool}

open MergerBands ColumnRay Fusion CertRefine TaggedLane ArchiveWindow
namespace Second

/-- Run the source pass on the actual stack. No historical search or
predicted refinement tree is required, and the cursor for the entire
candidate worklist is preserved across source tree reclamation. -/
theorem stackCandidates_runs (chain : (x.lane b).map (Loc.eval τ) = UpperChain T)
    {start : State} {base : Heap} {rel : _ → SiteData → Prop} {zs : List SiteData}
    (stack : CoalescingStack (fun j band => Pinned.Ready j base x (!b) τ band)
      base rel start.heap (saved start (arg 3)) raw.reverse zs blocks.reverse)
    (zero : saved start (arg 9) = .nil) (empty : saved start (cell 31) = .nil)
    (legal : J.Legal) {j : PointerBridgeSearch.Links} (path : Tagged base (x.lane b) j)
    (src : (x.lane b).map Loc.point = source J G b)
    (regs : Fin R_win → Word) (nil : regs (win 8) = .nil) :
    let input := Banks.store start.reg (scratch regs) start.heap
    ∃ (t : State) (y : WideState), ∃ g ys k, let final := Banks.store t.reg y.reg t.heap
      let peak := start.size + capacity ys + C_col_space*(1+width ys.reverse)
      (Second.Direction.stage b).Runs input final k peak ∧ SweepAudit (Second.Direction.stage b) input final k peak ∧
      y.reg headReg = .nil ∧ t.reg (port 0) = front (ys.reverse.map SiteData.addr) ∧
      saved t (arg 3) = .nil ∧ saved t (arg 9) = .nil ∧
      Second.Direction.bit t = Second.Direction.first (interiorBands raw) (Second.Direction.bit start) ∧
      Retained base .nil g (saved t (cell 31)) zs.reverse ∧
      (∀ z ∈ ys.reverse, ReverseTree (!b) t.heap z ∧ saved t (arg 1) = z.flags ∧
        saved t (arg 4) = {z with closed := false}.flags) ∧
      Pushed (!b) g .nil t.heap ys ∧ Worklist t.heap ys.reverse ∧
      blocks.Forall₂ (CandidateModels (!b) τ) ys ∧
      (∀ z ∈ zs.reverse, Clean t.heap z) ∧
      (∀ i, i ∈ t.heap ↔ i ∈ base ∨ i ∈ zs.map SiteData.addr ∨ i ∈ owned ys) ∧
      Direction.Keeps start t ∧ Pinned.Located g (x.lane b) (x.lane (!b)) ys ∧
      k + archiveReserve ys ≤ 394*raw.length + buildCost ys + work ys.reverse + 32 := by
  intro input
  obtain ⟨v,g,d,one,_,split,tape,ret,_,fixed,flag⟩ := Second.Direction.pack_all stack zero empty
  rw [List.reverse_reverse] at tape flag
  obtain ⟨t,ys,k,two,_,out,models,head,nil',save,ends,found,pay⟩ := Pinned.fuse_with_ends tape split
  have first : (Second.Direction.combine (!b)).Runs start t _ (start.size + capacity ys) :=
    (Routine.seq_runs (port 27) one two).mono le_rfl (by have := one.output_size;omega)
  obtain ⟨y,run,hp,last⟩ := Pinned.from_fusion tape ret.rows.1 path chain
    legal src out models ends head regs nil (fun _ => .nil)
  have call := Second.Direction.stage_runs (b:=b) first run hp
  obtain ⟨pos,blank,zro,rows,flags⟩ := out.phaseTwo head nil'
  have packed := (save.trans (preserved_candidates (!b) t)) (cell 31) (by unfold Protected;decide)
  have dir := (save.trans (preserved_candidates (!b) t)) (cell 32) (by unfold Protected;decide)
  have same : Second.Direction.bit (candidates (!b) t) = Second.Direction.bit v := by
    rw [Second.Direction.bit,Second.Direction.bit,dir]
  rw [←packed] at ret
  have bound : t.heap.keys.card ≤ start.size + capacity ys := first.output_size
  have go := call.mono le_rfl (show max _ (bandPeak t.heap (width ys.reverse)) ≤
    start.size + capacity ys + C_col_space*(1+width ys.reverse) by unfold bandPeak;omega)
  refine ⟨candidates (!b) t,y,g,ys,_,go,sweep_audit go,last,pos,blank,zro,same.trans flag,ret,flags,
    out,rows,models,fun z m => (ret.rows.2.2 z m).mono out.contains,?_,
    fixed.trans (.of_preserved (save.trans (preserved_candidates (!b) t))),by simpa using found,?_⟩
  · intro i
    change i ∈ t.heap ↔ _
    rw [out.domain,(ret.lookup i).1,List.map_reverse,List.mem_reverse,or_assoc]
    tauto
  rw [List.length_reverse]
  omega

end Second
end DCH.Unified.Merger.TwoPhaseEngine
