module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.IndexColumns
public import DCH.Unified.Merger.PhysMergerFinal.Finish.MarginRemainder
import Mathlib.Tactic

/-! The washed incident and shortcut arrays account exactly for the retained archive, including duplicate hits. -/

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

variable (left : Chosen ls rt beforeHeap low_) (right : Chosen ls rt beforeHeap high_)
  (clean : CutUndo.Cleaned job (ls 5) (rt 5) finalHeap k)
  (pr : Projection job (ls 5) (rt 5) x σ)
include left right clean pr

variable {ll tt : DisjointCoreBack.Segment}
  (old : ∀ d, Targets job.x d (job.x.archive (!d))) (body : x.bodyIds.Nodup)
  (hits : ∀ d, Targets x d (x.archive (!d)))
  (remember : ∀ d, List.Forall₂ SameTargets (bg.stock d) (keep d))
  (split : ∀ d, x.archive d = (if d then tt.fresh else ll.fresh) ++ keep d)
include old body hits remember split

theorem source (loc : Located job tab) (col : Columns job k tab)
    {book : Old.Journal} {washed : Heap}
    (coverage : Old.Coverage book (layout x (Indexing.mapped job σ tab)) x job.data.archive bg.stock)
    (pins : PinsAt (layout x (Indexing.mapped job σ tab)) x k)
    (ed : CutUndo.Edits k washed (Finish.Margin.touched book)) :
    Source (layout x (Indexing.mapped job σ tab)) x washed ll tt keep := by
  have oldbody : job.x.bodyIds.Nodup := by
    obtain ⟨_,_,_,_,live,_⟩ := job.post.indices
    exact (List.nodup_cons.mp live.graph.unique).2
  apply Source.of_targets (pr.unique actual edit loc body) split (fun _ _ m => Indexing.active m)
  · intro d s m
    have new_ : Targets x d (keep (!d)) := by
      intro z mz
      exact hits d z (by rw [split];exact List.mem_append_right _ mz)
    rcases s with v|z
    · have mv : v ∈ x.lane d := by simpa [HitBalance.slots] using m
      rw [pr.lane] at mv
      obtain ⟨u,mu,rfl⟩ := List.mem_map.mp mv
      have mem := in_all mu
      obtain ⟨idx,q,rd,read⟩ := col u mem
      refine retained_hits body new_ (remember (!d)) m rfl ?_
      apply coverage.remainder pins ed m
      have clear := pr.clear actual edit loc mem
      simp only [address,layout,names,pr.addr _ mem,pr.mapped_eq _ mem]
      simp only [busy,Indexing.fields,rd,Option.map_some,
        Option.getD_some,decide_eq_false clear,Bool.false_eq_true,ite_false,four_read read]
      exact previous_incident actual edit (old d) mu _ idx
    have mz : z ∈ x.cuts d := by simpa [HitBalance.slots] using m
    obtain ⟨c,mc,key,no,no'⟩ := pr.cut d _ mz
    refine retained_hits body new_ (remember (!d)) m rfl ?_
    apply coverage.remainder pins ed m
    obtain ⟨q,rd,tags⟩ := batch.old_cut_hits actual edit w₀ e₀ left right run clean mc no no'
    have hit := List.mem_map_of_mem (f:=Cut.addr) (Cut.both mz)
    have occ : Sum.inr c ∈ HitBalance.slots job.x d := by
      simpa [HitBalance.slots] using (CutList.retained_mem.mp mc).1
    have prev := ((old_targets job (old d)).direct (unique_names oldbody) occ).requests_eq
    change requests names (job.data.archive (!d)) c.addr =
      (hitList (job.data.archive (!d)) c.edge).map Word.ptr at prev
    rw [key] at rd
    simp only [busy,Indexing.fields,address,layout,rd,Option.map_some,
      Option.getD_some,decide_eq_true hit,ite_true]
    rw [←key,prev]
    exact tags
  intro d z mz
  apply hits d z
  rw [split]
  apply List.mem_append_left
  cases d <;> exact mz

end WiredBatch

end DCH.Unified.Merger.PhysMergerFinal.Finish
