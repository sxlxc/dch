module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.SurfaceInput
public import DCH.Unified.Merger.PhysMergerFinal.Finish.WestClosed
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

set_option maxRecDepth 16384
namespace Block
open BackPrep
open DisjointCoreCreate

def supplyLane (M : ℕ) (b d : Bool) : LaneInputs M :=
  {limit := if d = b then walked M false else .nil}

def onHand (M : ℕ) (b : Bool) : Lookup (3072+M) :=
  ⟨fun _ => .nil,rCopy ⟨0,by omega⟩ ⟨0,by omega⟩,supplyLane _ b⟩

def originLimit (b : Bool) (l : Loc) (d : Bool) : Word := if d = b then .ptr l.addr else .nil

variable {M : ℕ} {D : Directory} {k : ℕ} {r : Frame (A (3072+M))}
  {q : Routed r y events div initial final s a elapsed work} {w : SpineBack.Window}
  {c : Records q} {x : Data} {g : Heap} {n : ℕ}

theorem Surface.on_hand (intro_ : Surface D k q c)
    (dirt : ∀ d, w.dirty d = []) (limit : w.limit = originLimit b a.left)
    (middle : w.sites.mid = (q.pass.result.fresh.map Prod.snd).map (Incident.site (Assemble.relabel q))) :
    ∃ v, (onHand M b).call.Runs ((onHand M b).start q) ⟨v,q.output.heap⟩ 1 y.size ∧
      Provided q v c (onHand M b).inputs w := by
  let z := onHand M b
  let i : Fin (3072+M) := ⟨0,by omega⟩
  let t := (z.start q).put i ((z.start q).reg i)
  have run : z.call.Runs (z.start q) t 1 (z.start q).size := rCopy_runs _ _ _
  have same : (z.start q).size = y.size := q.size
  rw [same] at run
  refine ⟨t.reg,run,?_,?_,?_,?_⟩
  · rw [intro_.left];rfl
  · rw [intro_.right];rfl
  · intro d
    refine ⟨?_,?_⟩
    · rw [dirt]; rfl
    rw [limit]
    by_cases eq : d = b
    · subst d
      simp only [onHand,supplyLane,originLimit,ite_true]
      exact intro_.west _
    simp only [onHand,supplyLane,originLimit,ite_eq_right eq]
    rfl
  rw [SpineBack.Window.fresh,middle,List.map_map]
  rfl

theorem Surface.starts (_intro_ : Surface D k q c)
    (graph : Graph x n g)
    (map : x.lane b = (job.data.lane b).map (Relabel.loc (Assemble.relabel q)))
    (limit : w.limit = originLimit b a.left)
    (closed : ∀ᶠ t in levels, ∃ e : Slab t (frontSource job.post),
      ∀ z ∈ w.sites.mid.head?, z.polarity = !b ∧
        let cols := SpineCore.Init.Axis.columns t (painted t J G) x
        e.w.faces.p.point.1 ≤ cols.lo z ∧ cols.lo z ≤ (job.lo.eval t).1) :
    Selective.Starts x w J G := by
  have read : w.limit b = .ptr a.left.addr :=
    (congrFun limit b).trans (ite_eq_left rfl)
  unfold Selective.Starts
  filter_upwards [walk_start (a:=a) (zs:=w.sites.mid) (l:=q.selected.ls)
    (t:=q.selected.rs) (word:=w.limit b) graph map read,closed] with t run live d
  obtain ⟨e,hz⟩ := live
  by_cases eq : d = b
  · subst d
    exact run e _ fun _ m _ => (hz _ m).2
  intro z m ne
  have pol := (hz z m).1
  rw [pol] at ne
  cases b <;> cases d <;> contradiction

end Block

end DCH.Unified.Merger.PhysMergerFinal.Finish
