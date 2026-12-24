module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.PreparedIndex
import Mathlib.Tactic

/-! The exact prepared heap supplies all three initial fields of the back plan. The site header's updated predecessor is read from the same heap. -/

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

theorem reassign {xs : List Event} (assigned : Assignments x h jobs xs)
    (kept : ∀ i ∈ dividers xs, k.lookup i = h.lookup i)
    (head : ∀ z ∈ jobs, h.lookup z.site.addr = some (siteRow z.site z.before z.after_) →
       k.lookup z.site.addr = some (siteRow z.site (rebind k z).before z.after_)) :
    Assignments x k (reheader k jobs) xs := by
  induction jobs generalizing xs with
  | nil => cases xs <;> trivial
  | cons z jobs ih =>
    cases xs with
    | nil => contradiction
    | cons e xs =>
      obtain ⟨cur,more⟩ := assigned
      obtain ⟨q,lk,one,two⟩ := cur.link
      have eq : boxHead (reheader k jobs) = boxHead jobs := by
        rw [boxHead,boxHead,reheader_boxes]
      have live : z.box ∈ dividers (e::xs) := cur.box.symm ▸ List.mem_cons_self
      refine ⟨⟨cur.box,cur.pair,cur.west,cur.east,⟨q,(kept z.box live).trans lk,one,?_⟩,
        head z List.mem_cons_self cur.header,cur.vacant,cur.alone,cur.outside,cur.ports⟩,
        ih more (fun i m => kept i (.tail _ m)) (fun i m => head i (.tail _ m))⟩
      exact two.trans eq.symm

theorem WiredBatch.open_jobs (a : WiredBatch low_ high_ y events div archive u' g wire post boxes ps jobs bg)
    (actual : Built job) (edit : PerturbedEdit I K b p xs J G flip)
    (pair : Pair west east ⟨lane,wire.heap⟩)
    (w₀ : Fresh archive ps b false sta change wire w)
    (e₀ : Fresh archive ps b true sta change wire e')
    (search : Bridge.Searches job events div) :
    let frame := siteLinkHeap w e' pair.r.output.heap
    Nonempty (QueueInput (queueStart frame events) (emitted events) frame
      (queuePhy frame div job.ext)) ∧ Tracks job.data job.data.jump frame ∧
      Wiring job.data frame (emitted events) (reheader frame jobs) := by
  intro frame
  have rows := a.queue_field actual edit pair w₀ e₀
  obtain ⟨tracks,old⟩ := a.wiring
  obtain ⟨tab,table,apart⟩ := old.indexed
  obtain ⟨t,tab',eq⟩ := a.table actual edit pair w₀ e₀ table
  refine ⟨a.queue search rows,tracks.move ?_,⟨by rw [reheader_sites];exact old.unique,
    by rw [reheader_sites,reheader_boxes];exact old.boxes,
    by rw [reheader_sites];exact old.apart,old.free,?_,⟨t,tab',?_⟩⟩⟩
  · intro d i m
    obtain ⟨v,mv,rfl⟩ := List.mem_map.mp m
    obtain ⟨_,rd,_⟩ := node_info mv
    have lk := a.inc _ _ ((a.scrub.batch.node m).1.trans rd)
    exact (rows.node _ (inAll mv)).trans (rd.trans lk.symm)
  · refine reassign old.assignments ?_ (fun _ n => a.header actual edit pair w₀ e₀ n)
    intro i m
    have live : i ∈ post := Finmap.mem_keys.mp
      (a.after_.dividerDomain.symm ▸ List.mem_toFinset.mpr m)
    obtain ⟨r,rd⟩ := Finmap.mem_iff.mp live
    exact (rows.dividers_in _ _ rd).trans
      ((swapSplit a.after_.inventory.split).read (TieBookWrapper.leftRead rd)).symm
  intro v mv
  rw [eq v mv]
  exact apart _ mv

end DCH.Unified.Merger.PhysMergerFinal.Finish
