module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.CutPayloadReady
import Mathlib.Tactic

/-! Preparation records the original successor at the tail of each active slab. Renewal reconnects that exact locator link. -/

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

namespace Retiring
variable {m₀ : TieBookWrapper.Mem} {choice : z.Input} {q : Preparation (cutHeadField d) d m₀}

theorem cache_not_root (job : Work root I J K G u b flip p xs h f src out)
    (mv : v ∈ job.data.all) : root ≠ v.cache := by
  obtain ⟨sd,n⟩ := side_of_all mv
  obtain ⟨_,lk,fields,_⟩ := cache_fields job n
  obtain ⟨_,rd,ptr,_⟩ := job.post.chains.2
  intro eq
  rw [←eq] at lk
  cases Option.some.inj (lk.symm.trans rd)
  rw [fields 4 (by decide)] at ptr
  change TieBookWrapper.bit _ = _ at ptr
  cases t : ArchivePath.archives job.data false <;>
    simp [t,front,TieBookWrapper.bit,optPtr] at ptr

theorem Choice.Fits.cache_clear (a : Fits choice q) (actual : Start.Built job)
    (edit : PerturbedEdit I K b p xs J G flip) (mv : v ∈ job.data.all) :
    v.cache ∉ (Replay.saved q).keys ∧ v.cache ∉ q.plan.writeRows := by
  obtain ⟨sd,n⟩ := side_of_all mv
  have off (m : v.cache ∈ writes q) : False := by
    rcases a.touches m with ⟨_,mc,key⟩|⟨_,mq,eq⟩
    · exact (locator_off (surviving_shadow actual edit d) n (List.Subset.refl _)).2
        (List.mem_flatMap.mpr ⟨_,mc,key⟩)
    exact cache_ne job n mq eq
  refine ⟨fun m => off (Finset.mem_union_left _ (Finset.mem_union_right _ m)),?_⟩
  intro m
  rcases List.mem_cons.mp (List.mem_toFinset.mp m) with eq|hit
  · rw [a.plan.2.2.2.1] at eq
    exact cache_not_root job mv eq.symm
  exact off (Finset.mem_union_right _ (List.mem_toFinset.mpr hit))

theorem Choice.Fits.off_stop (a : Fits choice q) (actual : Start.Built job)
    (edit : PerturbedEdit I K b p xs J G flip) (mv : v ∈ job.data.all)
    (no : q.plan.stop ≠ some v.addr) : v.addr ∉ q.writeRows := by
  obtain ⟨sd,n⟩ := side_of_all mv
  have off := (locator_off (surviving_shadow actual edit d) n z.inc).1
  have not_cut : v.addr ∉ z.cs.map Cut.addr := fun hit => off ((Cut.addr_sub _).subset hit)
  intro hit
  simp only [Preparation.writeRows,a.retired,a.vertices,laneTail,List.mem_toFinset,
    List.mem_append,Option.mem_toList] at hit
  rcases hit with (e|e)|e
  · exact not_cut (List.mem_of_head? e)
  · exact not_cut (List.mem_of_getLast? e)
  exact no (by rw [DisjointCoreBack.Slab.Plan.stop,a.plan.1,e])

theorem Choice.Fits.stop_value (a : Fits choice q) (lk : job.ext.lookup i = some r)
    (hit : q.plan.stop = some i) : q.plan.after_ = r 1 := by
  have seen := next_saved (g:=job.ext) (job:=job) (fun _ _ => ⟨rfl,rfl⟩) z.span
  rw [DisjointCoreBack.Slab.Plan.stop,a.plan.1] at hit
  rw [laneTail,hit,RenewPrep.SavedNext] at seen
  obtain ⟨_,read,eq⟩ := seen
  cases Option.some.inj (read.symm.trans lk)
  exact a.plan.2.2.2.2.trans eq.symm

end Retiring

theorem Replay.both_stop {x y b c t s : Heap} {l r' : DisjointCoreBack.Slab.Plan}
    (left : DisjointCoreBack.Slab.Result l 6 (frame l h b s) x)
    (right : DisjointCoreBack.Slab.Result r' 7 (frame r' x c t) y)
    (live : i ∈ h)
    (old : i ∉ b.keys ∪ s.keys) (top : l.hook.root ≠ i)
    (old' : i ∉ c.keys ∪ t.keys) (top' : r'.hook.root ≠ i)
    (wrd : Word)
    (first : l.stop = some i → l.after_ = wrd)
    (last : r'.stop = some i → r'.after_ = wrd)
    (middle : l.stop ≠ some i → r'.stop ≠ some i →
      ∀ row, h.lookup i = some row → row 1 = wrd) :
    ∀ row, y.lookup i = some row → row 1 = wrd := by
  obtain ⟨_,lk⟩ := Finmap.mem_iff.mp live
  obtain ⟨_,rd,_,l₁⟩ := payload_read left lk old top
  obtain ⟨_,final,_,r₁⟩ := payload_read right rd old' top'
  intro row eq
  cases Option.some.inj (eq.symm.trans final)
  rw [r₁,l₁]
  split
  next e => exact last e
  next ne =>
    split
    next e => exact first e
    next no => exact middle no ne _ lk

end DCH.Unified.Merger.PhysMergerFinal.Finish
