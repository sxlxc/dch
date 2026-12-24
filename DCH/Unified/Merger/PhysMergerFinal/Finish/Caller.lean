module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.JobTape
import Mathlib.Tactic

/-! Caller rows remain independent of the event drain, incident table edits and bridge installation. -/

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

structure PreservedFrame (plan : Plan) (f : Heap) : Prop where
  safe : SafeFrame plan f
  live : Contains f plan.frame
  events_off : ∀ i ∈ f, i ∉ plan.events.map Event.slot
  sites_off : ∀ i ∈ f, i ∉ sites plan.jobs
  pointers : ∀ v ∈ plan.x.all, ∃ u, RoutedLoc plan.frame v u ∧ u.addr ∉ f

theorem WiredBatch.preserve (a : WiredBatch low_ high_ y events div archive u' g wire post boxes ps jobs bg)
    (actual : Built job) (edit : PerturbedEdit I K b p xs J G flip)
    (pair : Pair west east ⟨lane,wire.heap⟩)
    (w₀ : Fresh archive ps b false sta change wire w)
    (e₀ : Fresh archive ps b true sta change wire e')
    (win : Hull.Window) :
    PreservedFrame (proposal job events div jobs pair w e' win) f := by
  have outside {i : ℕ} (m : i ∈ f) : i ∉ activeRows boxes post archive events :=
    fun n => a.partition.sep _ n (Finmap.mem_union.mpr (.inr m))
  have dis : g.Disjoint f := by
    intro i n m
    exact job.post.disjoint _ (Finmap.mem_keys.mp (bg.sub (a.scrub.batch.keys ▸ Finmap.mem_keys.mpr n))) m
  constructor
  · intro i m
    constructor
    · intro hit
      have mem : i ∈ post := Finmap.mem_keys.mp
        (a.after_.dividerDomain.symm ▸ List.mem_toFinset.mpr hit)
      exact outside m (Finmap.mem_union.mpr (.inr (Finmap.mem_union.mpr (.inl mem))))
    intro d hit
    obtain ⟨v,mv,rfl⟩ := List.mem_map.mp hit
    obtain ⟨_,lk,_⟩ := node_info (job:=job) mv
    exact job.post.disjoint _ (Finmap.mem_of_lookup_eq_some lk) m
  · intro i r lk
    have m := Finmap.mem_of_lookup_eq_some lk
    have rd : wire.heap.lookup i = some r := by
      rw [a.partition.eq,Finmap.lookup_union_right (outside m),
        Finmap.lookup_union_right (fun n => dis _ n m),lk]
    change (siteLinkHeap w e' pair.r.output.heap).lookup i = some r
    rw [a.kept w₀ e₀ (fun n => outside m (aux_in (.inl n)))
      (fun n => outside m (aux_in (.inr n)))]
    exact (pair.prepared actual edit (Finmap.mem_of_lookup_eq_some rd)
      (fun _ n => (job.post.disjoint _ (Finmap.mem_of_lookup_eq_some n) m).elim)).trans rd
  · intro i m hit
    have mem : i ∈ CrossingWire.eventHeap (emitted events) := by
      rw [←Finmap.mem_keys,CrossingWire.eventHeap_keys,List.mem_toFinset];exact hit
    exact outside m (Finmap.mem_union.mpr (.inr (Finmap.mem_union.mpr (.inr
      (Finmap.mem_union.mpr (.inl mem))))))
  · intro i m hit
    change i ∈ sites (reheader _ jobs) at hit
    rw [reheader_sites] at hit
    exact outside m (aux_in (.inr (a.header_idx hit)))
  intro v mv
  obtain ⟨u,⟨_,lk,ptr,cut⟩,rd⟩ := a.scrub.batch.index mv
  obtain ⟨j,eq,now⟩ := a.locator (idx:=u) actual edit pair w₀ e₀ mv
    ⟨⟨_,a.inc _ _ lk,ptr,cut⟩,a.inc _ _ rd⟩
  exact ⟨j,now,by rw [eq];exact dis _ (Finmap.mem_of_lookup_eq_some rd)⟩

theorem PreservedFrame.install (frame : PreservedFrame plan f)
    (a : Prepared plan) (done : Bridged plan qs rs finalHeap) :
    Contains f finalHeap := by
  obtain ⟨g,ids,drain,_,_,tab,table,ins⟩ := done.rows
  obtain ⟨_,_,apart⟩ := a.wire.indexed
  intro i r lk
  have m := Finmap.mem_of_lookup_eq_some lk
  have rd := (drain.keep _ (frame.events_off _ m) (frame.safe _ m).1).trans (frame.live _ _ lk)
  refine (ins.same _ (frame.safe _ m).2 (Finmap.mem_of_lookup_eq_some rd) (frame.sites_off _ m)
    ?_).trans rd
  intro v mv eq
  obtain ⟨u,⟨⟨_,lk,ptr,_⟩,_⟩,outside⟩ := frame.pointers v mv
  obtain ⟨⟨_,rd,ptr',_⟩,_⟩ := table.rows v mv
  have pair := (apart _ mv).1
  rw [List.mem_append,not_or] at pair
  cases Option.some.inj (rd.symm.trans ((drain.keep _ pair.1 pair.2).trans lk))
  apply outside
  rwa [(Word.ptr.inj (ptr.symm.trans ptr')).trans eq]

end DCH.Unified.Merger.PhysMergerFinal.Finish
