module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.CutPayload
public import DCH.Unified.Merger.PhysMergerFinal.Finish.CutUndoFrame
public import DCH.Unified.Merger.PhysMergerFinal.Finish.CutAlloc
import Mathlib.Tactic

/-! Every non-suppressed cut is still live after renewal with all four pre-edit hit slots. -/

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

theorem Retiring.Chosen.off (a : Chosen ls rt beforeHeap z) (key : Word.ptr i ≠ ls 5)
    (other : Word.ptr i ≠ rt 5) : i ∉ z.cs.map Cut.addr := by
  rw [a.cuts,toRetire]
  split
  · intro m
    unfold Tip.picked at m
    split at m
    next e =>
      obtain rfl := List.mem_singleton.mp m
      exact key e.symm
    next e _ =>
      obtain rfl := List.mem_singleton.mp m
      exact other e.symm
    contradiction
  simp

theorem Retiring.cut_away {sd : Bool}
    (mc : c ∈ surviving job sd) (miss : c.addr ∉ z.cs.map Cut.addr) : c.addr ∉ z.cs.flatMap Cut.ids := by
  intro hit
  obtain ⟨q,mq,key⟩ := List.mem_flatMap.mp hit
  obtain ⟨_,_,_,_,live,_⟩ := job.post.indices
  have nd := (List.nodup_append.mp (List.nodup_append.mp
    (List.nodup_cons.mp live.graph.unique).2).1).2.1
  obtain rfl := Scrubbing.same_cut nd (Cut.both (CutList.retained_mem.mp mc).1)
    (Cut.both (CutList.retained_mem.mp (z.inc mq)).1) c.addr List.mem_cons_self key
  exact miss (List.mem_map_of_mem mq)

namespace WiredBatch

variable (batch : WiredBatch low_ high_ y events div archive u' g wire post boxes ps jobs bg)
  (actual : Start.Built job) (edit : PerturbedEdit I K b p xs J G flip)
  (w₀ : Fresh archive ps b false sta change wire w)
  (e₀ : Fresh archive ps b true sta change wire e')
  (left : Chosen ls rt beforeHeap low_) (right : Chosen ls rt beforeHeap high_)
  (run : WithCuts (proposal job events div jobs pair w e' win) qs rs finalHeap)
include batch actual edit w₀ e₀ left right run

theorem cut_payload (mc : c ∈ surviving job d) (no : Word.ptr c.addr ≠ ls 5)
    (no' : Word.ptr c.addr ≠ rt 5) :
    ∃ r, finalHeap.lookup c.addr = some r ∧ ∀ i, r (cutFields i) = optPtr (c.hitSites i) := by
  obtain ⟨middle,_,bridge,cut,renew⟩ := run.rows
  obtain ⟨s,t,z,sep,away⟩ := batch.duo actual edit w₀ e₀ pair bridge
  obtain ⟨u,first,last⟩ := z.results cut renew
  obtain ⟨_,deck,_,fields⟩ := surviving_shadow actual edit d
  obtain ⟨_,_,rd⟩ := deck.payload _ mc
  obtain ⟨r,lk,content⟩ := fields _ mc _ rd
  have low : c.addr ∉ pair.l.cs.flatMap Cut.ids := by
    rw [pair.left.retired];exact Retiring.cut_away mc (left.off no no')
  have high : c.addr ∉ pair.r.cs.flatMap Cut.ids := by
    rw [pair.right.retired];exact Retiring.cut_away mc (right.off no no')
  have read := batch.inc _ _ ((batch.scrub.batch.away (left.off no no') (right.off no no')).trans ((bg.cut d c mc _ List.mem_cons_self).trans lk))
  have old := Finmap.mem_of_lookup_eq_some read
  have before := Finmap.mem_keys.mp (prep_grows pair.l (Finmap.mem_keys.mpr old))
  have still := Finmap.mem_keys.mp (prep_grows pair.r (Finmap.mem_keys.mpr before))
  have same := batch.protected_row actual edit pair w₀ e₀ bridge still
    (.inl ⟨_,limb_cut mc List.mem_cons_self⟩)
  have nr : root ≠ c.addr := fun eq => (List.nodup_cons.mp deck.unique).1 (List.mem_map.mpr ⟨_,mc,eq.symm⟩)
  have lo := Replay.preserve_payload (i:=c.addr) first (fun hit => (Finset.mem_union.mp hit).elim
    (fun mem => low (List.mem_toFinset.mp (by rwa [Replay.saved_keys] at mem)))
    (fun m => sep _ (Finmap.mem_keys.mp m) old)) (by erw [pair.left.plan.2.2.2.1];exact nr)
  have hi := Replay.preserve_payload (i:=c.addr) last (fun hit => (Finset.mem_union.mp hit).elim
    (fun mem => high (List.mem_toFinset.mp (by rwa [Replay.saved_keys] at mem)))
    (fun m => away _ (Finmap.mem_keys.mp m) before)) (by erw [pair.right.plan.2.2.2.1];exact nr)
  obtain ⟨_,beforeRead,keep⟩ := ((prep_keep pair.l low).trans (prep_keep pair.r high)) _ read
  obtain ⟨_,out,after_⟩ := (lo.trans hi) _ (same.trans beforeRead)
  refine ⟨_,out,?_⟩
  intro i
  rw [after_ _ (by fin_cases i <;> unfold Replay.payload Replay.stable <;> decide),
    keep _ (by fin_cases i <;> decide),content _ (by fin_cases i <;> unfold Retiring.body <;> decide)]
  fin_cases i <;> rfl

theorem targets_live (i : ℕ) (m : CutUndo.Targets job (ls 5) (rt 5) i) :
    i ∈ finalHeap := by
  obtain ⟨n,h,d,c,mc,rfl⟩ := m
  obtain ⟨_,lk,_⟩ := batch.cut_payload actual edit w₀ e₀ left right run mc n h
  exact Finmap.mem_of_lookup_eq_some lk

theorem old_cut_hits (clean : CutUndo.Cleaned job (ls 5) (rt 5) finalHeap k)
    (mc : c ∈ surviving job d) (no : Word.ptr c.addr ≠ ls 5) (no' : Word.ptr c.addr ≠ rt 5) :
    ∃ q, k.lookup c.addr = some q ∧
      (Indexing.four cutFields q).Perm ((hitList (job.data.archive (!d)) c.edge).map Word.ptr) := by
  obtain ⟨_,lk,tags⟩ := batch.cut_payload actual edit w₀ e₀ left right run mc no no'
  exact clean.hits actual mc no no' lk tags

end WiredBatch

end DCH.Unified.Merger.PhysMergerFinal.Finish
