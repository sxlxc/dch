module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.PublicationFeed
public import DCH.Unified.Merger.PhysMergerFinal.Finish.PublicationMount
public import DCH.Unified.Merger.PhysMergerFinal.Finish.RoutedPrice
public import DCH.Unified.Merger.PhysMergerFinal.Finish.Supplied
public import DCH.Unified.Merger.PhysMergerFinal.Finish.ClearJumps
import Mathlib.Tactic

/-! Publication of the replayed, indexed graph, with timing charged to this run and this clipped window. -/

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
open Retiring

open DisjointCoreCreate.Relabel (Links)
variable {M : ℕ} {r : Frame (A M)}
  {q : Routed r y events div initial final s a elapsed work} {z : Lookup M}
  {c : Records q} {a' : Body q c}
  {tags : Links} {x : Data} {tab : IncidentTable}
  {base placed : Heap} {D : Directory} {u' : Name} {w : SpineBack.Window}
  {k n α γ m A' total : ℕ} {v : Fin M → Word}

abbrev indexed (α γ : ℕ) := Traversal.indexed (100+α) (priceRate α γ)

theorem Body.Image.publish (img : a'.Image D x tags u' w base placed tab)
    (actual : Built job) (edit : PerturbedEdit I K b p xs J G flip)
    (free : job.x.Unanchored) (nil : ∀ d i dir, job.x.jump d i dir = none)
    (old : SpineFront.HistoricalTips job.x I K b) (search : Bridge.Searches job events div)
    (prior : AtView D root I K u k h job.x p)
    (packet : ∀ v ∈ job.vs, ∀ i ∈ v.base, i = D.base v.point.pt)
    (fc : Predict q c a'.ids x tags)
    (rim : IndexedHull.Updated job.x x c.win D I J K G p u u')
    (renewal : KeptGeometry x J G) (guard : Guarded x J G)
    (clean : DisjointCoreCreate.Boundaries x) (firm : FirmTrees job.x)
    (start : Selective.Starts x w J G) (local_ : Selective.Local x w J G)
    (left : w.left = job.l) (right : w.right = job.right)
    (west : (w.cuts false).mid.map Loc.addr = c.plan.left.vs.map Loc.addr)
    (east : (w.cuts true).mid.map Loc.addr = c.plan.right.vs.map Loc.addr)
    (ev : z.call.Runs (z.start q) ⟨v,q.output.heap⟩ n y.size)
    (ok : Provided q v c z.inputs w)
    (bound : α ≤ 99900) (price : Records.Charges q c a'.join x w α γ m)
    (mask : MaskData job x img.incoming.masks)
    (accept : img.incoming.accepts (regs q ∘ Repair.serviceSlot))
    (entry : total + (z.fixed b + n) ≤ elapsed+1+(work+1+(q.time+1+m)) + A'*units I J xs) :
    ∃ packet_ : Published (indexed α γ) D ((indexed α γ).pricing.balance I K job.x)
      A' total q z, packet_.pub.setup.code = img.incoming.code := by
  obtain ⟨order,stored,events⟩ := Records.order c actual edit
  rw [←ok.fresh] at order stored
  have replay := a'.replayed actual edit search fc
  obtain ⟨hits,full⟩ := replay.hits img.slots
  obtain ⟨mounted,vacant⟩ := img.mounted actual edit free old search prior packet fc rim
  have plain : ∀ d i dir, x.jump d i dir = none := by
    rw [mounted.index.jump]
    exact Cleared.plan_none c actual edit nil
  have logic := mounted.logical_of_renewal a'.join.joined edit (before job).logical.cert
    (.inr renewal) hits full
  have pay := Records.redeem q c edit search a'.left a'.right a'.join logic
    west east ok.fresh bound price
  refine ⟨⟨c,0,elapsed+1+(work+1+(q.time+1+m)),u',w,
    ⟨a'.join,a'.dst,left,right,order,stored,c.read.rootAt,events,a'.core,a'.tracks,
      a'.tape,x,base,placed,tab,mounted,img.placedRows,img.contacts,img.origins,hits,full,
      img.incoming,start,local_,w.visits,Traversal.locality logic west east,pay,.inr renewal,
      ⟨⟨guard,renewal.tags,renewal.history⟩,vacant,plain,clean,
        fc.firm (Indexing.sound_pass q.pass) firm⟩,mask⟩,
    by simpa only [Context.original_registers] using a'.commit,accept,v,n,ev,ok,?_⟩,rfl⟩
  rw [Nat.zero_add]
  exact entry

end Block
end DCH.Unified.Merger.PhysMergerFinal.Finish
