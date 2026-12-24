module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.IndexBatch
import Mathlib.Tactic

/-! Allocated owners, both fresh segments, and the retained frame after the cleaned join. -/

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

namespace Indexing
variable {left right : Word}

end Indexing
namespace WiredBatch
variable (batch : WiredBatch low_ high_ y events div archive u' g wire post boxes ps jobs bg)
  (actual : Start.Built job) (edit : PerturbedEdit I K b p xs J G flip)
  (w₀ : Fresh archive ps b false sta change wire w)
  (e₀ : Fresh archive ps b true sta change wire e')
  (run : WithCuts (proposal job events div jobs pair w e' win) qs rs finalHeap)
include batch actual edit w₀ e₀ run

variable {left right : Word} (clean : CutUndo.Cleaned job left right finalHeap k)
  (prep : Prepared (proposal job events div jobs pair w e' win))
include clean prep


theorem allocated :
    ∃ ids, Allocated job (proposal job events div jobs pair w e' win) k archive boxes ids bg := by
  obtain ⟨middle,bridge,transfer⟩ := batch.clean_rows actual edit w₀ e₀ run clean
  obtain ⟨tmp,ids,drain,_,_,tab,table,ins⟩ := bridge.rows
  have loc := batch.located actual edit pair w₀ e₀ drain table
  let plan := proposal job events div jobs pair w e' win
  have raw : ∀ i ∈ ids, i ∈ (emitted events).map Event.slot ∨ i ∉ pair.r.output.heap := by
    intro i m
    by_cases n : i ∈ (emitted events).map Event.slot
    · exact .inl n
    refine .inr (fun live => ins.fresh _ m ?_)
    rw [←Finmap.mem_keys,drain.domain,proposal,BackPrep.siteLinkHeap_keys]
    exact Finset.mem_sdiff.mpr ⟨Finmap.mem_keys.mpr live,List.mem_toFinset.not.mpr n⟩
  have before {i} (m : i ∈ wire.heap) : i ∈ pair.r.output.heap :=
    Finmap.mem_keys.mp (prep_grows pair.r (prep_grows pair.l (Finmap.mem_keys.mpr m)))
  have outside (i) (m : i ∈ ids) : i ∉ bg.ext ∧ ¬Watch plan f i ∧ i ∉ archive ∧ i ∉ boxes := by
    have apart : ¬(i ∈ archive ∨ i ∈ boxes) := fun yes => (raw i m).elim (batch.aux yes).2.1
      (fun free => free (before (batch.aux yes).1))
    refine ⟨?_,?_,not_or.mp apart⟩
    · intro mem
      exact (raw i m).elim (batch.event_off (fun n => batch.off n mem)).1
        (fun free => free (before (batch.ext_in mem)))
    intro hit
    have marked : Marked job.data (emitted events) f i := prep.marked hit
    exact (raw i m).elim (batch.event_unmarked actual edit marked)
      (fun free => free (before (batch.watch actual edit marked).1))
  refine ⟨ids,outside,ins.unique,?_,?_⟩
  · have step (z : Job) (i : ℕ) (mz : z ∈ plan.jobs) (mi : i ∈ ids)
        (wr : z.Written middle i) : z.Written k i := by
      have keys : i ∈ wire.heap ∨ i ∉ pair.r.output.heap := by
        rcases raw i mi with hit|hit
        · have ev : i ∈ CrossingWire.eventHeap (emitted events) := by
            rw [←Finmap.mem_keys,CrossingWire.eventHeap_keys,List.mem_toFinset];exact hit
          exact .inl (batch.partition.eq ▸ Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr
            (.inr (Finmap.mem_union.mpr (.inr (Finmap.mem_union.mpr (.inl ev))))))))
        exact .inr hit
      have mh : z.site.addr ∈ sites plan.jobs := List.mem_map_of_mem mz
      rw [show plan.jobs = reheader (siteLinkHeap w e' pair.r.output.heap) jobs from rfl,reheader_sites] at mh
      have mb : z.site.addr ∈ archive ∨ z.site.addr ∈ boxes := .inr (batch.header_idx mh)
      exact ⟨(transfer _ (Finmap.mem_of_lookup_eq_some wr.1) (outside _ mi).1 keys).trans wr.1,
        (transfer _ (Finmap.mem_of_lookup_eq_some wr.2)
          (batch.off (aux_in mb)) (.inl (batch.aux mb).1)).trans wr.2⟩
    suffices ∀ js is_, List.Forall₂ (fun (z : Job) i => z.Written middle i) js is_ →
        js ⊆ plan.jobs → is_ ⊆ ids → List.Forall₂ (fun (z : Job) i => z.Written k i) js is_ from
      this _ _ ins.rows (List.Subset.refl _) (List.Subset.refl _)
    intro js is_ rows
    induction rows with
    | nil => exact fun _ _ => .nil
    | cons h _ ih =>
      intro sub incl
      exact .cons (step _ _ (sub List.mem_cons_self) (incl List.mem_cons_self) h)
        (ih (fun _ m => sub (.tail _ m)) (fun _ m => incl (.tail _ m)))
  intro i mi no
  obtain ⟨wireLive,ev,div⟩ := batch.aux mi
  have free := batch.off (aux_in mi)
  have notab : OutsideTable job.data tab i := by
    intro v mv e
    obtain ⟨_,read,addr⟩ := loc _ mv
    exact free ((addr.symm.trans e) ▸ Finmap.mem_of_lookup_eq_some ((bg.index _ mv _ read).trans read.record))
  have away : Away job.data i := by
    intro d hit
    obtain ⟨_,m,rfl⟩ := List.mem_map.mp hit
    obtain ⟨_,lk,_⟩ := node_info m
    exact free (Finmap.mem_of_lookup_eq_some ((bg.nodes _ (by cases d <;> simp [Data.all,m])).trans lk))
  have live : i ∈ tmp := by
    rw [←Finmap.mem_keys,drain.domain,proposal,BackPrep.siteLinkHeap_keys]
    exact Finset.mem_sdiff.mpr ⟨Finmap.mem_keys.mpr (before wireLive),List.mem_toFinset.not.mpr ev⟩
  have same := ins.same i away live no notab
  have full : i ∈ middle := by rw [Finmap.mem_iff,same];exact Finmap.mem_iff.mp live
  exact (transfer _ full free (.inl wireLive)).trans (same.trans (drain.keep _ ev div))

end WiredBatch

end DCH.Unified.Merger.PhysMergerFinal.Finish
