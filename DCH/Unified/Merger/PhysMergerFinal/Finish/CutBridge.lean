module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.CutShield
public import DCH.Unified.Merger.PhysMergerFinal.Finish.Proposal
import Mathlib.Tactic

/-! Retired shortcuts, prepared lane data, and newly allocated scratch
rows survive the entire bridge installation, including queue release. -/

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
variable {enc : Start.Enclosed job mid} {target : RunMem} {elapsed : ℕ} {τ : Params}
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
open BackPrep (FreshSites siteLinkHeap)
variable {sta change : List SiteData}
  {l r' : DisjointCoreBack.Segment}
  {west : low_.Input} {east : high_.Input} {lane : Fin 16 → Word}
open BackChain (Preparation Agrees)
open RenewPrep (laneTail)
variable {w : FreshSites l} {e' : FreshSites r'}
variable {plan : Plan} {win : Hull.Window} {qs : List GuardWindow.Queue.Ticket} {rs : List SearchResult}
  {finalHeap : Heap}


namespace WiredBatch
variable (a : WiredBatch low_ high_ y events div archive u' g wire post boxes ps jobs bg)
  (actual : Built job) (edit : PerturbedEdit I K b p xs J G flip)
  (pair : Pair west east ⟨lane,wire.heap⟩)
  (w₀ : Fresh archive ps b false sta change wire w)
  (e₀ : Fresh archive ps b true sta change wire e')

include a

theorem ext_in (m : i ∈ bg.ext) : i ∈ wire.heap := by
  obtain ⟨r,rd⟩ := Finmap.mem_iff.mp (show i ∈ g by
    rwa [←Finmap.mem_keys,a.scrub.batch.keys,Finmap.mem_keys])
  exact Finmap.mem_of_lookup_eq_some (a.inc i r rd)

theorem event_off (m : i ∉ activeRows boxes post archive events) :
    i ∉ (emitted events).map Event.slot ∧ i ∉ dividers (emitted events) ∧
      i ∉ sites jobs ∧ i ∉ archive ∧ i ∉ boxes := by
  have sep : i ∉ boxes := fun n => m (aux_in (.inr n))
  refine ⟨?_,?_,fun n => sep (a.header_idx n),fun n => m (aux_in (.inl n)),sep⟩
  · intro n
    have ev : i ∈ CrossingWire.eventHeap (emitted events) := by
      rw [←Finmap.mem_keys,CrossingWire.eventHeap_keys,List.mem_toFinset]
      exact n
    exact m (Finmap.mem_union.mpr (.inr (Finmap.mem_union.mpr (.inr
      (Finmap.mem_union.mpr (.inl ev))))))
  intro n
  have live : i ∈ post := Finmap.mem_keys.mp
    (a.after_.dividerDomain.symm ▸ List.mem_toFinset.mpr n)
  exact m (Finmap.mem_union.mpr (.inr (Finmap.mem_union.mpr (.inl live))))

include actual edit w₀ e₀

theorem located {tmp : Heap}
    (drain : Rerouted (emitted events) (siteLinkHeap w e' pair.r.output.heap) tmp qs rs)
    (table : JobTable job.data tmp tab (reheader (siteLinkHeap w e' pair.r.output.heap) jobs)) :
    Retiring.Located job tab := by
  intro v mv
  obtain ⟨d,md⟩ := Ticket.locate mv
  obtain ⟨idx,⟨_,rd,ptr,mark⟩,rec_⟩ := (job.post.live d v md).2
  have before := a.inc _ _ ((a.scrub.batch.lane d _ md).1.trans rd)
  obtain ⟨r',lk,eq⟩ := pair.locator actual edit mv _ before
  have m := Finmap.mem_keys.mp (bg.limbs_in d actual edit (limb_loc md List.mem_cons_self))
  obtain ⟨off,sep,_⟩ := a.event_off (fun n => a.off n m)
  obtain ⟨_,hit,ptr',_⟩ := (table.rows v mv).loc
  rw [drain.keep _ off sep,a.keep_ext w₀ e₀ m] at hit
  cases Option.some.inj (hit.symm.trans lk)
  exact ⟨idx,⟨⟨_,rd,ptr,mark⟩,rec_⟩,Word.ptr.inj
    (ptr'.symm.trans ((eq 6 (by decide)).trans ptr))⟩

theorem protected_row (done : Bridged (proposal job events div jobs pair w e' win) qs rs finalHeap)
    (live : i ∈ pair.r.output.heap)
    (safe : (∃ d, i ∈ limbs job d) ∨ i ∉ wire.heap) :
    finalHeap.lookup i = pair.r.output.heap.lookup i := by
  obtain ⟨tmp,ids,drain,_,_,tab,table,ins⟩ := done.rows
  have index := a.located actual edit pair w₀ e₀ drain table
  have facts : i ∉ activeRows boxes post archive events ∧ Away job.data i ∧
      OutsideTable job.data tab i := by
    rcases safe with ⟨d,m⟩ | free
    · exact ⟨fun n => a.off n (Finmap.mem_keys.mp (bg.limbs_in d actual edit m)),
        lane_away actual edit m,table_away actual edit index m⟩
    refine ⟨fun n => free (a.partition.eq ▸ Finmap.mem_union.mpr (.inl n)),?_,?_⟩
    · intro d m
      obtain ⟨_,mv,rfl⟩ := List.mem_map.mp m
      obtain ⟨_,lk,_⟩ := node_info mv
      exact free (a.ext_in (Finmap.mem_of_lookup_eq_some ((bg.nodes _ (by cases d <;> simp [Data.all,mv])).trans lk)))
    intro v mv e
    obtain ⟨idx,full,eq⟩ := index _ mv
    rw [←e,eq] at free
    exact free (a.ext_in (Finmap.mem_of_lookup_eq_some ((bg.index _ mv _ full).trans full.record)))
  obtain ⟨off,away,out⟩ := facts
  obtain ⟨ev,sep,headers,plain,boxes⟩ := a.event_off off
  have same : tmp.lookup i = pair.r.output.heap.lookup i :=
    (drain.keep _ ev sep).trans (a.kept w₀ e₀ plain boxes)
  have mem : i ∈ tmp := by rw [Finmap.mem_iff,same];exact Finmap.mem_iff.mp live
  exact (ins.same _ away mem (by rw [proposal,reheader_sites];exact headers) out).trans same

end WiredBatch
end DCH.Unified.Merger.PhysMergerFinal.Finish
