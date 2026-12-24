module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.IndexColumns
public import DCH.Unified.Merger.PhysMergerFinal.Finish.CleanCore
public import DCH.Unified.Merger.PhysMergerFinal.Finish.FreeLane
public import DCH.Unified.Merger.PhysMergerFinal.Finish.MarginSurvey
import Mathlib.Tactic

/-! Reindex only writes to the index rows. Neither the segment header links
nor the two shortcut passes can install a cache anchor. -/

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
  {job : Start.Work root I J K G u b flip p xs h f src out} {bg : Basis job}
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
open HitBalance (edge)
variable {σ : Loc → Loc} {keep : Bool → List SiteData}

namespace Vacant

theorem poke (m : At h v) (o : Option ℕ) (j : Fin 10) (val : Word) (off : (7 : Fin 10) ≠ j) :
    At (updField h o j val) v := by
  cases o
  · exact m
  exact Hull.Field.keep (show Hull.Field h v.cache 7 .nil from m) (.inr off)

theorem patch (m : At h v) (z : Ends) {j : Fin 10} (off : (7 : Fin 10) ≠ j) :
    At (z.patch j h) v := by
  unfold Ends.patch
  exact poke (poke (poke (poke (poke m _ _ _ (by decide)) _ _ _ (by decide)) _ _ _
    (by decide)) _ _ _ (by decide)) _ _ _ off

theorem segment {M : Layout} {P : ℕ → Prop} {j : Fin 10}
    {us : List Reindex.Update} (audit : Audit M P l h j us) (stable : ¬M.mutable v.cache)
    (m : At h v) (off : (7 : Fin 10) ≠ j) : At ((replaces l us).result j h) v := by
  have same := (audit.only.keeps h).2 _ stable
  apply patch _ _ off
  change At (Reindex.apply h us) v
  unfold At
  rw [same]
  exact m

theorem segments {M : Layout} {P : ℕ → Prop} {lo hi : DisjointCoreBack.Segment}
    (input : Input M P h l r') (one : lo.Ready h) (two : hi.Ready (lo.result 4 h))
    (eq : siteArgs lo hi = siteArgs l r') (stable : ¬M.mutable v.cache) (m : At h v) :
    At (siteHeap lo hi h) v := by
  obtain ⟨us,vs,done,same⟩ := input.replay one two eq
  rw [same]
  exact segment done.east stable (segment done.west stable m (by decide)) (by decide)

end Vacant

namespace WiredBatch
variable (batch : WiredBatch low_ high_ y events div archive u' g wire post boxes ps jobs bg)
  (actual : Start.Built job) (edit : PerturbedEdit I K b p xs J G flip)
  (w₀ : Fresh archive ps b false sta change wire w)
  (e₀ : Fresh archive ps b true sta change wire e')
  {joined : Join (proposal job events div jobs pair w e' win)}
  (run : CleanJoin job ls rt (proposal job events div jobs pair w e' win) joined)
include batch actual edit w₀ e₀ run

theorem free_join {freshL freshR : List SiteData}
    (free : job.x.Unanchored)
    (project : Projection job (ls 5) (rt 5) x σ) (loc : Located job tab)
    (same : Indexing.Steady (layout x (Indexing.mapped job σ tab)) run.base run.stage.heap)
    (refL : Refers l freshL) (refR : Refers r' freshR)
    (check : Input (layout x (Indexing.mapped job σ tab))
      (Watch (proposal job events div jobs pair w e' win) f)
      run.stage.heap (select l freshL) (select r' freshR)) :
    ∀ v ∈ x.all, Vacant.At joined.t.heap v := by
  intro v mem
  rw [project.all] at mem
  obtain ⟨q,mq,rfl⟩ := List.mem_map.mp mem
  have old := Vacant.after_front actual free edit mq
  have cache := batch.cache_after actual edit w₀ e₀ run.rebuilt mq
  have start : Vacant.At run.stage.heap q := by
    unfold Vacant.At
    rw [same.2 _ (project.no_lane actual edit loc mq (.inr rfl)),(run.scrubbed.lanes actual edit mq).2,cache]
    exact old
  have eq : siteArgs run.l run.r = siteArgs (select l freshL) (select r' freshR) := by
    rw [run.args,siteArgs,siteArgs,refL.input,refR.input]
    rfl
  rw [run.finalHeap]
  unfold Vacant.At
  rw [project.cache _ mq]
  exact Vacant.segments check run.west run.east eq
    (project.no_lane actual edit loc mq (.inr rfl)) start

end WiredBatch

end DCH.Unified.Merger.PhysMergerFinal.Finish
