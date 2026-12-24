module
public import DCH.Unified.Merger.TwoPhaseEngine.SecondStep
public import DCH.Unified.Merger.TwoPhaseEngine.Coalesce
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


open Set TaggedLane ColumnRay Fusion
namespace Second
variable {S T : Finset Point} {H : Finset Shortcut} {tab : CandidateTable T}
    {block : HeldSegment S H tab} {τ : Params} {z : SiteData} {side : Bool}
    {x : Data} {f : Heap} {lane : List Loc}

variable {s : State} {j : PointerBridgeSearch.Links} {I : Inputs} {K : Finset Point}
  {b : Bool} {zs : List SiteData}

open MergerBands DCH.Unified.JoinDelete
variable {u : Opening.Mem} {regs : Fin R_tp → Word}

def walk : WideCode :=
  repeatWhileNeq (Fin.castAdd R_tp (win 1)) (Fin.castAdd R_tp (win 8)) (Fin.castAdd R_tp (win 8)) tick

def width : List SiteData → ℕ
  | [] => 0
  | y::ys => max y.inner.length (width ys)

def work (ys : List SiteData) :=
  1 + 22*ys.length + bandRate*(ys.length + (ys.map fun y => y.inner.length).sum)

theorem walkNodes_runs {blocks : List (HeldSegment S H tab)}
    (rows : Worklist u.heap zs) (cur : u.reg (win 1) = front (zs.map SiteData.addr))
    (nil : u.reg (win 8) = .nil)
    (live : zs ≠ [] → NodeRows x u.heap b) (path : Tagged u.heap (x.lane b) j)
    (chain : (x.lane b).map (Loc.eval τ) = UpperChain T)
    (models : blocks.Forall₂ (CandidateModels side τ) zs)
    (ends : ∀ y ∈ zs, y.lo.vertex ∈ x.lane b ∧ y.hi.vertex ∈ x.lane b)
    (legal : I.Legal) (src : (x.lane b).map Loc.point = source I K b)
    (regs : Fin R_tp → Word) :
    ∃ t, walk.Runs (Banks.store u.reg regs u.heap) t (work zs) (bandPeak u.heap (width zs)) ∧
      t.heap = u.heap ∧ t.reg (Fin.castAdd R_tp (win 1)) = .nil := by
  induction models generalizing u regs with
  | nil =>
    have stop : (Banks.store u.reg regs u.heap).reg (Fin.castAdd R_tp (win 1)) = .nil :=
      (Banks.left_reg ..).trans cur
    exact ⟨_,(whileNeq_done (stop.trans ((Banks.left_reg ..).trans nil).symm)).mono
      (by simp [work]) (Nat.le_add_right ..),rfl,stop⟩
  | @cons block y blocks ys model more ih =>
    let v := u.put (win 1) (front (ys.map SiteData.addr))
    have pos : u.reg (win 1) = .ptr y.addr := cur
    have ne : (Banks.store u.reg regs u.heap).reg (Fin.castAdd R_tp (win 1)) ≠
        (Banks.store u.reg regs u.heap).reg (Fin.castAdd R_tp (win 8)) := by
      rw [Banks.left_reg,Banks.left_reg,pos,nil];simp
    obtain ⟨lo,hi⟩ := ends y List.mem_cons_self
    obtain ⟨ar,step⟩ := tickNodes_runs regs rows pos (live (by simp)) path chain model lo hi legal src
    have dif : win 8 ≠ win 1 := fun eq =>
      (by decide : (8:Fin 124) ≠ 1) (Fin.ext (congrArg (fun i : Fin R_win => i.val) eq))
    have zero : v.reg (win 8) = .nil := by simp [v,Store.put,dif,nil]
    obtain ⟨t,go,hp,done⟩ := ih (u:=v) rows.2 (by simp [v,Store.put]) zero (fun _ => live (by simp)) path
      (fun z m => ends z (.tail _ m)) ar
    have call := whileNeq_step ne step go
    refine ⟨_,call.mono ?_ ?_,hp,done⟩
    · simp only [work,List.length_cons,List.map_cons,List.sum_cons,Nat.mul_add,Nat.mul_one]
      omega
    change max (max u.size (bandPeak u.heap y.inner.length))
      (max u.size (bandPeak u.heap (width ys))) ≤ _
    simp [width,bandPeak,Store.size,C_col_space]

theorem walk_runs {blocks : List (HeldSegment S H tab)}
    (rows : Worklist u.heap zs) (cur : u.reg (win 1) = front (zs.map SiteData.addr))
    (nil : u.reg (win 8) = .nil)
    (live : zs ≠ [] → Direct.Live x u.heap b) (path : Tagged u.heap (x.lane b) j)
    (chain : (x.lane b).map (Loc.eval τ) = UpperChain T)
    (models : blocks.Forall₂ (CandidateModels side τ) zs)
    (ends : ∀ y ∈ zs, y.lo.vertex ∈ x.lane b ∧ y.hi.vertex ∈ x.lane b)
    (legal : I.Legal) (src : (x.lane b).map Loc.point = source I K b)
    (regs : Fin R_tp → Word) :
    ∃ t, walk.Runs (Banks.store u.reg regs u.heap) t (work zs) (bandPeak u.heap (width zs)) ∧
      t.heap = u.heap ∧ t.reg (Fin.castAdd R_tp (win 1)) = .nil :=
  walkNodes_runs rows cur nil (fun ne _ m => node (live ne) m) path chain models ends legal src regs

end Second

end DCH.Unified.Merger.TwoPhaseEngine
