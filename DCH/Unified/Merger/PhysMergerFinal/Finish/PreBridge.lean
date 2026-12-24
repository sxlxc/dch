module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.PreLink
public import DCH.Unified.Merger.PhysMergerFinal.Finish.CutShield
import Mathlib.Tactic

/-! The bridge installation preserves the caller, the locator fields, and the predecessor's link. -/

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

theorem Prepared.keep_loc (prep : Prepared plan) (done : Bridged plan qs rs finalHeap)
    (m : v ∈ plan.x.all) : finalHeap.lookup v.addr = plan.frame.lookup v.addr := by
  obtain ⟨_,_,drain,_,_,tab,table,ins⟩ := done.rows
  obtain ⟨_,_,apart⟩ := prep.wire.indexed
  have dis := (apart _ m).1
  rw [List.mem_append,not_or] at dis
  obtain ⟨⟨_,read,_⟩,_⟩ := table.rows _ m
  apply (ins.same _ (table.loc _ m).1 (Finmap.mem_of_lookup_eq_some read) ?_
    (table.loc _ m).2).trans (drain.keep _ dis.1 dis.2)
  intro hit
  obtain ⟨z,mz,e⟩ := List.mem_map.mp hit
  exact (table.jobs _ mz).2.2.2 (List.mem_map.mpr ⟨_,m,e.symm⟩)

theorem WiredBatch.bridge_loc (a : WiredBatch low_ high_ y events div archive u' g wire post boxes ps jobs bg)
    (actual : Built job) (edit : PerturbedEdit I K b p xs J G flip)
    (pair : Pair west east ⟨lane,wire.heap⟩)
    (w₀ : Fresh archive ps b false sta change wire w)
    (e₀ : Fresh archive ps b true sta change wire e')
    (prep : Prepared (proposal job events div jobs pair w e' win))
    (done : Bridged (proposal job events div jobs pair w e' win) qs rs finalHeap)
    (m : v ∈ job.data.all) : Fields job.ext finalHeap v.addr (fun j => j ≠ 1) := by
  obtain ⟨d,md⟩ := Ticket.locate m
  intro r read
  have rd := a.inc _ _ ((a.scrub.batch.lane d v md).1.trans read)
  obtain ⟨_,lk,eq⟩ := pair.locator actual edit m _ rd
  exact ⟨_,(prep.keep_loc done m).trans ((a.keep_ext w₀ e₀ (bg.addr actual edit md)).trans lk),eq⟩

def Marked (x : Data) (events : List Event) (f : Heap) (i : ℕ) :=
  ((∃ d, i ∈ nodes x d) ∨ i ∈ dividers events) ∨ i ∈ f

theorem Prepared.marked (prep : Prepared plan) (m : Watch plan f i) :
    Marked plan.x plan.events f i := by
  unfold Watch Protected at m
  rwa [prep.box_ids] at m

theorem WiredBatch.watch (a : WiredBatch low_ high_ y events div archive u' g wire post boxes ps jobs bg)
    (actual : Built job) (edit : PerturbedEdit I K b p xs J G flip)
    (m : Marked job.data (emitted events) f i) :
    i ∈ wire.heap ∧ (∀ d, i ∉ limbs job d) ∧ i ∉ archive ∧ i ∉ boxes := by
  have cut (d) (n : i ∈ limbs job d) := Finmap.mem_keys.mp (bg.limbs_in d actual edit n)
  have off (n : i ∈ g ∪ f) : i ∉ archive ∧ i ∉ boxes :=
    ⟨fun hit => a.partition.sep _ (aux_in (.inl hit)) n,
      fun hit => a.partition.sep _ (aux_in (.inr hit)) n⟩
  rw [a.partition.eq]
  rcases m with (⟨sd,hit⟩|hit)|hit
  · obtain ⟨_,_,rd,_⟩ := (a.scrub.batch.node hit).2
    have n : i ∈ g ∪ f := Finmap.mem_union.mpr (.inl (Finmap.mem_of_lookup_eq_some rd))
    exact ⟨Finmap.mem_union.mpr (.inr n),fun _ m => lane_away actual edit m _ hit,off n⟩
  · have n : i ∈ post := by rwa [←Finmap.mem_keys,a.after_.dividerDomain,List.mem_toFinset]
    have live : i ∈ activeRows boxes post archive events :=
      Finmap.mem_union.mpr (.inr (Finmap.mem_union.mpr (.inl n)))
    refine ⟨Finmap.mem_union.mpr (.inl live),fun d m => a.off live (cut d m),?_,?_⟩
    · exact fun x => a.after_.inventory.disjoint _ n (Finmap.mem_union.mpr (.inr (Finmap.mem_union.mpr (.inl x))))
    exact fun x => a.after_.inventory.split.sep _ x (Finmap.mem_union.mpr (.inl n))
  have n : i ∈ g ∪ f := Finmap.mem_union.mpr (.inr hit)
  exact ⟨Finmap.mem_union.mpr (.inr n),fun d m => bg.disjoint  _ (cut d m) hit,off n⟩

end DCH.Unified.Merger.PhysMergerFinal.Finish
