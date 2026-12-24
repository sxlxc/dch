module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.Kept
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Finish
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreBack DisjointCoreFront DisjointCoreWindow PerturbCmp Filter
open SpineCore SpineBack MergerBands
open DCH.JoinDelete.Physical (Directory)
open TieBookWrapper (Heap Name Split volume values delivered)
open scoped Classical
open Start.Launch (StageWidth Report Register Refreshed)
set_option maxRecDepth 4096
set_option maxHeartbeats 800000
variable {root : ℕ} {I J : Inputs} {K G : Finset Point} {u : Name} {b flip : Bool}
  {p : Point} {xs : List Point} {h f : Heap} {src out : Start.Memory} {mid : Start.CursorMem}
  {job : Start.Work root I J K G u b flip p xs h f src out}
open Start
open Start.Refinement (First RunMem Slots arena active)
open TwoPhaseEngine
open DisjointCoreTwoPhase (R_tp port saved)
open GuardWindowBridge.Schedule (Event)
variable {a : Start.Enclosed job mid} {target : RunMem} {elapsed : ℕ} {τ : Params}
  {N : ℕ} {events : List Event} {div : Heap}

open DisjointCoreTwoPhase
open GuardWindowBridge Schedule
open CertRefine.Seed (Contains)
variable {s y : DisjointCoreTwoPhase.State} {work : ℕ} {initial final : Refine.Scratch}
  {archive : Heap}

variable {first : First a target elapsed τ}

namespace Block
open BackPrep (Source)
open Tip (coord detector guard Matches)
variable {t : Finish.State (Reserve N)} {r : Fin bankSize → Word}

def detectOne (east : Bool) : Fin 8 → Source bankSize :=
  ![.copy (old (SpineFront.arg (if east then 127 else 126))),
    .copy (ix (coord 0)),.copy (ix (coord 1)),.copy (ix (coord 2)),.nil,.nil,.nil,.nil]

def detectArgs : Fin (8+8) → Source bankSize :=
  Fin.addCases (m:=8) (n:=8) (detectOne false) (detectOne true)

def detect := Banks.join (detector false) (detector true) 4

theorem input (d : Saved job y r) (east : Bool) :
    Dock.data (detectOne east) r = Tip.initial (guard job east).addr job.a.pivot.point := by
  funext i
  fin_cases i
  · cases east
    · exact (congrFun d.words _).trans job.west
    exact (congrFun d.words _).trans job.east
  · exact d.pivot 0
  · exact d.pivot 1
  · exact d.pivot 2
  all_goals rfl

def duration := Tip.fee + 1 + Tip.fee

theorem detect_runs {g : Heap} (d : Saved job y r) (sub : Contains job.ext g) :
    ∃ l h : Tip.Register, detect.Runs ⟨Dock.data detectArgs r,g⟩ (Banks.store l h g)
      duration g.keys.card ∧ Tip.Seen job l h := by
  obtain ⟨⟨l,lg⟩,run,sl,lo⟩ := Tip.detector_runs sub false
  obtain ⟨⟨h,hg⟩,go,sh,hi⟩ := Tip.detector_runs sub true
  change lg = g at sl
  change hg = g at sh
  subst lg hg
  rw [←input d] at run go
  have eq : (⟨Dock.data detectArgs r,g⟩ : Store (8+8) 10) =
      Banks.store (Dock.data (detectOne false) r) (Dock.data (detectOne true) r) g := by
    apply (Store.mk.injEq ..).mpr
    refine ⟨?_,rfl⟩
    funext i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;>
      simp only [Dock.data,detectArgs,Fin.addCases_left,Fin.addCases_right]
  rw [eq]
  refine ⟨_,_,(Banks.runs 4 run go).mono le_rfl (max_le le_rfl le_rfl),?_⟩
  rintro (_|_)
  · exact lo
  exact hi

def nil := postBank (port 8)
def fee := Dock.cost nil detectArgs + 1 + duration

def test (dst : Fin (8+8) ↪ Fin N) :=
  Dock.load (layout N) (dst.trans (spareMap N)) (fun i j => free N i (dst j)) nil detectArgs detect

theorem test_runs (dst : Fin (8+8) ↪ Fin N) (d : Saved job y (t.reg ∘ layout N))
    (sub : Contains job.ext t.heap) (empty : y.reg (port 8) = .nil) :
    ∃ l h : Tip.Register, (test dst).Runs t
      (RegisterMap.store (dst.trans (spareMap N)) t.reg (Banks.store l h t.heap)) fee t.size ∧
      Tip.Seen job l h := by
  obtain ⟨l,h,run,seen⟩ := detect_runs d sub
  have blank : t.reg (layout N nil) = .nil := (congrFun d.post _).trans empty
  have go := Dock.load_runs _ (dst.trans (spareMap N)) (fun i j => free N i (dst j))
    nil detectArgs blank run
  exact ⟨_,_,go.mono le_rfl (max_le le_rfl le_rfl),seen⟩

end Block

end DCH.Unified.Merger.PhysMergerFinal.Finish
