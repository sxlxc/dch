module
public import DCH.Unified.Merger.TwoPhaseEngine.PinnedPack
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


namespace Second.Pinned
open Fusion CertRefine DCH.Unified.JoinDelete
open FingerTree24Mut (Step)

open MergerBands ColumnRay TaggedLane
variable {J : Inputs} {b : Bool} {G : Finset Point} {τ : Params}
theorem from_fusion {S T : Finset Point} {H : Finset Shortcut} {tab : CandidateTable T}
    {blocks : List (HeldSegment S H tab)} {ys : List SiteData} {x : Data}
    {t : State} {base g h : Heap} {w : Word} {j : PointerBridgeSearch.Links}
    (tape : Tape g x (!b) τ h w blocks)
    (sub : Seed.Contains base g) (path : Tagged base (x.lane b) j)
    (chain : (x.lane b).map (Loc.eval τ) = UpperChain T)
    (legal : J.Legal) (src : (x.lane b).map Loc.point = source J G b)
    (out : Pushed (!b) g .nil t.heap ys)
    (models : blocks.Forall₂ (CandidateModels (!b) τ) ys)
    (ends : Endpoints x (!b) ys) (head : t.reg (port 1) = front (ys.reverse.map SiteData.addr))
    (regs : Fin R_win → Word) (nil : regs (win 8) = .nil) (scratch : Fin R_tp → Word := t.reg) :
    let start := Banks.store (Function.update regs (win 1) (t.reg (port 1))) scratch t.heap
    ∃ y, walk.Runs start y (work ys.reverse) (bandPeak t.heap (width ys.reverse)) ∧
      y.heap = t.heap ∧ y.reg headReg = .nil := by
  have live : ys.reverse ≠ [] → Nodes x t.heap b := by
    intro ne
    cases tape with
    | nil => cases models;exact (ne rfl).elim
    | cons tail data _ => simpa using data.nodes.mono out.contains
  have same : Tagged t.heap (x.lane b) j := by
    apply path.move
    intro v m
    obtain ⟨pre,post,eq⟩ := List.append_of_mem m
    obtain ⟨_,_,_,_,rd⟩ := TaggedLane.read path eq
    exact (out.contains _ _ (sub _ _ rd)).trans rd.symm
  let a : Opening.Mem := ⟨Function.update regs (win 1) (t.reg (port 1)),t.heap⟩
  have zero : a.reg (win 8) = .nil := by
    have dif : win 8 ≠ win 1 := fun eq =>
      (by decide : (8:Fin 124) ≠ 1) (Fin.ext (congrArg (fun i : Fin R_win => i.val) eq))
    simp [a,dif,nil]
  have jobs : Worklist t.heap ys.reverse := by simpa using out.rows.2 [] trivial rfl
  exact walkNodes_runs (u:=a) jobs (by simp [a,head]) zero live same chain
    (List.forall₂_reverse_iff.mpr models) (fun y m => by simpa using ends y (List.mem_reverse.mp m))
    legal src scratch

end Second.Pinned
end DCH.Unified.Merger.TwoPhaseEngine
