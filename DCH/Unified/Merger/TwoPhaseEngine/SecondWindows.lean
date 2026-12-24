module
public import DCH.Unified.Merger.TwoPhaseEngine.FusedEnds
public import DCH.Unified.Merger.TwoPhaseEngine.SecondHandoff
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

variable {D : Directory} {r : ℕ} {I J : Inputs} {K G : Finset Point} {u : Name}
  {b flip : Bool} {p : Point} {xs : List Point} {f : Heap} {s : Opening.Mem} {τ : Params}
  {scan : ReachableScan D r I J K G u b flip p xs f s}


open MergerBands ColumnRay Fusion CertRefine TaggedLane ArchiveWindow
namespace Second

theorem width_le (ys : List SiteData) : width ys ≤ (ys.map fun y => y.inner.length).sum := by
  induction ys with
  | nil => exact le_rfl
  | cons y ys ih => rw [width,List.map_cons,List.sum_cons];omega

theorem from_fusion {S T : Finset Point} {H : Finset Shortcut} {tab : CandidateTable T}
    {blocks : List (HeldSegment S H tab)} {ys : List SiteData} {x : Data}
    {t : State} {base g h : Heap} {w : Word} {j : PointerBridgeSearch.Links}
    (tape : BandTape g x (!b) τ h w blocks)
    (sub : Seed.Contains base g) (path : Tagged base (x.lane b) j)
    (chain : (x.lane b).map (Loc.eval τ) = UpperChain T)
    (legal : J.Legal) (src : (x.lane b).map Loc.point = source J G b)
    (out : Pushed (!b) g .nil t.heap ys)
    (models : blocks.Forall₂ (CandidateModels (!b) τ) ys)
    (ends : Endpoints x (!b) ys) (head : t.reg (port 1) = front (ys.reverse.map SiteData.addr))
    (regs : Fin R_win → Word) (nil : regs (win 8) = .nil) :
    let start := Banks.store (Function.update regs (win 1) (t.reg (port 1))) t.reg t.heap
    ∃ y, walk.Runs start y (work ys.reverse) (bandPeak t.heap (width ys.reverse)) ∧
      y.heap = t.heap ∧ y.reg headReg = .nil := by
  have live : ys.reverse ≠ [] → Direct.Live x t.heap b := by
    intro ne
    cases tape with
    | nil => cases models;exact (ne rfl).elim
    | cons tail data _ => simpa using data.live.mono out.contains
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
  exact walk_runs (u:=a) jobs (by simp [a,head]) zero live same chain
    (List.forall₂_reverse_iff.mpr models) (fun y m => by simpa using ends y (List.mem_reverse.mp m))
    legal src t.reg

end Second

end DCH.Unified.Merger.TwoPhaseEngine
