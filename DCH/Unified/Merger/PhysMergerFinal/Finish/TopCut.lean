module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.TopFront
public import DCH.Unified.Merger.PhysMergerFinal.Finish.IndexCutKeys
public import DCH.Unified.Merger.PhysMergerFinal.Finish.CutDuo
import Mathlib.Tactic

/-! A renewal with an empty replacement changes exactly one root field when the retiring run touches the head. -/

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

open CrossingWire (Item WireStore wireArgs wireCrossingsRoutine)
variable {wire : WireStore} {post boxes : Heap} {ps : List Item} {jobs : List Job}

open Retiring
variable {low_ : Choice job false} {high_ : Choice job true} {g : Heap}
  {u' : Store (16+16) 10}

open TieBookWrapper (Row)
variable {i : ℕ} {v : Loc} {d : Bool} {tab : IncidentTable}
  {x : Data} {cs : List Cut} {r : Row} {k : Heap} {idx : IncidentRec}

open GuardWindow
open LocalSearch (Clipped Fence)
open CrossingWire (restrictRows restrictRows_lookup QueueRows)
open SymbolicBridgeSearch (SymSepRow TaggedPointRow)
variable {finalHeap phy : Heap} {e : Event} {ys : List Event}

open ArchivePath (Walk)
open BackPrep (FreshSites siteLinkHeap)
open CrossingWire (sideSites)
variable {first : First a target elapsed τ} {sta change : List SiteData}
  {l r' : DisjointCoreBack.Segment}
  {west : low_.Input} {east : high_.Input} {lane : Fin 16 → Word}

open BackChain (Preparation)
open RenewPrep (laneTail)
variable {w : FreshSites l} {e' : FreshSites r'}

variable {plan : Plan} {win : Hull.Window} {qs : List GuardWindow.Queue.Ticket} {rs : List SearchResult}

variable {beforeHeap : Heap} {ls rt : Tip.Register} {c : Cut} {z : Choice job d}
  {pair : Pair low_.blank high_.blank ⟨lane,wire.heap⟩}


open Indexing


open DisjointCoreCreate BackChain
namespace Retiring.Choice

variable {m : TieBookWrapper.Mem} {a₀ : Preparation (cutHeadField d) d m}
def updateRoot (z : Choice job d) (row : Row) :=
  if z.left = [] then Function.update row (cutHeadField d) (front (z.right.map Cut.addr))
  else row

theorem Fits.root_off (fit : z.Fits z.blank a₀) (actual : Built job)
    (edit : PerturbedEdit I K b p xs J G flip) : root ∉ writes a₀ :=
  fun mem => Finset.disjoint_left.mp (fit.off actual edit) mem (Finset.mem_insert_self ..)

theorem updateRoot_head (before : r (cutHeadField d) = front ((surviving job d).map Cut.addr)) :
    z.updateRoot r (cutHeadField d) = front ((z.left ++ z.right).map Cut.addr) := by
  rw [updateRoot]
  split
  · rename_i empty
    simp [empty]
  rename_i non
  rw [before,z.pieces]
  cases e : z.left with
  | nil => contradiction
  | cons v vs => rfl

theorem updateRoot_keep {j : Fin 10} (off : j ≠ cutHeadField d) :
    z.updateRoot r j = r j := by
  rw [updateRoot]
  split <;> simp [off]

theorem unchanged_hook (sep : root ∉ Shared.changed a₀.plan)
    (fit : z.Fits z.blank a₀) (lk : k.lookup root = some r) :
    (a₀.plan.hook.result (cutHeadField d) [] k).lookup root = some (z.updateRoot r) := by
  simp only [Shared.changed,List.mem_toFinset,List.mem_append,Option.mem_toList,not_or] at sep
  rw [Slab.Hook.result,updField_lookup_ne _ _ sep.1.1.2,Slab.Hook.forward]
  have pre := sep.1.1.1
  rw [fit.plan.2.2.2.1] at pre ⊢
  simp only [entry,hook,Slab.tail,List.map_nil,List.getLast?_nil,Mark.frontCut,front,
    List.head?_nil,optPtr,ite_true,updateRoot]
  cases eq : z.left with
  | nil => exact updField_lookup_self _ _ lk
  | cons u us =>
    change (z.left.map Cut.addr).getLast? ≠ some root at pre
    rw [eq] at pre
    cases v : ((u::us).map Cut.addr).getLast? with
    | none => simp at v
    | some i =>
      rw [v] at pre
      exact (updField_lookup_ne _ _ pre).trans lk

private theorem trace_off {b : Bool} {vs : List Loc} {cs : List Cut} {ws : Mark.Writes}
    (tr : Mark.Trace b vs cs ws) {i : ℕ} (off : i ∉ vs.map Loc.addr) :
    i ∉ Mark.keys ws := by
  induction tr with
  | done => simp [Mark.keys]
  | skip _ _ ih | enter _ _ ih | leave _ _ ih =>
    exact ih (fun m => off (List.mem_cons_of_mem _ m))
  | @mark v vs c cs ws _ _ ih =>
    have head : i ≠ v.addr := fun eq => off (by simp [eq])
    have tail := ih (fun m => off (List.mem_cons_of_mem _ m))
    exact fun m => (List.mem_cons.mp m).elim head tail


theorem Fits.root_read {s t start : Heap} (fit : z.Fits z.blank a₀)
    (actual : Built job) (edit : PerturbedEdit I K b p xs J G flip)
    (res : Slab.Result a₀.plan (cutHeadField d) (Replay.frame a₀.plan start s t) k)
    (lk : start.lookup root = some r) (sep : root ∉ s.keys ∪ t.keys) :
    k.lookup root = some (z.updateRoot r) := by
  have miss : root ∉ Shared.changed a₀.plan :=
    fun m => fit.root_off actual edit (Finset.mem_union_right _ m)
  have stop : a₀.plan.stop ≠ some root :=
    fun e => miss (by simp [Shared.changed,e])
  have vs : root ∉ a₀.plan.vs.map Loc.addr :=
    fun m => miss (by simp [Shared.changed,m])
  have read := (Replay.frame_same (p:=a₀.plan) sep stop).trans lk
  obtain ⟨_,pub,rfl⟩ := res.output
  obtain ⟨s,cs,ws,apart,_,eq,_,tr,rfl⟩ := pub.parts
  rw [fit.plan.2.1] at eq
  obtain rfl : cs = [] := List.map_eq_nil_iff.mp eq
  rw [updField_lookup_ne _ _ stop]
  apply unchanged_hook miss fit
  rw [Mark.away (trace_off tr vs),Finmap.lookup_union_right (fun n =>
    apart _ n (Finmap.mem_of_lookup_eq_some read)),Slab.clear_away vs,read]
end Retiring.Choice

end DCH.Unified.Merger.PhysMergerFinal.Finish
