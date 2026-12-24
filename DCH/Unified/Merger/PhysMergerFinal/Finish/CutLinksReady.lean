module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.CutLinks
import Mathlib.Tactic

/-! The original locator path is intact after the two slab renewals, including the temporary tails. -/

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

namespace WiredBatch
variable (batch : WiredBatch low_ high_ y events div archive u' g wire post boxes ps jobs bg)
  (actual : Start.Built job) (edit : PerturbedEdit I K b p xs J G flip)
  (w₀ : Fresh archive ps b false sta change wire w)
  (e₀ : Fresh archive ps b true sta change wire e')
  (run : WithCuts (proposal job events div jobs pair w e' win) qs rs finalHeap)
include batch actual edit w₀ e₀ run

theorem path_after (mv : v ∈ job.data.all) :
    Retiring.Fields job.ext finalHeap v.addr (fun j => j ≠ 7) := by
  obtain ⟨middle,_,bridge,cut,renew⟩ := run.rows
  obtain ⟨s,t,z,sep,away⟩ := batch.duo actual edit w₀ e₀ pair bridge
  obtain ⟨u,left,right⟩ := z.results cut renew
  obtain ⟨d,n⟩ := side_of_all mv
  have key := limb_loc n List.mem_cons_self
  have wireLive := batch.ext_in (Finmap.mem_keys.mp (bg.limbs_in d actual edit key))
  have full := Finmap.mem_keys.mp (prep_grows pair.r (prep_grows pair.l (Finmap.mem_keys.mpr wireLive)))
  have eq := batch.protected_row actual edit pair w₀ e₀ bridge full (.inl ⟨_,key⟩)
  have mem : v.addr ∈ middle := by rw [Finmap.mem_iff,eq];exact Finmap.mem_iff.mp full
  obtain ⟨old,top,pre⟩ := pair.left.locate actual edit mv
  obtain ⟨old',top',pre'⟩ := pair.right.locate actual edit mv
  have l : v.addr ∉ (Replay.saved pair.l).keys ∪ s.keys := fun n =>
    (Finset.mem_union.mp n).elim old (fun m => sep _ (Finmap.mem_keys.mp m) wireLive)
  have r : v.addr ∉ (Replay.saved pair.r).keys ∪ t.keys := fun n =>
    (Finset.mem_union.mp n).elim old' (fun m => away _ (Finmap.mem_keys.mp m)
      (Finmap.mem_keys.mp (prep_grows pair.l (Finmap.mem_keys.mpr wireLive))))
  have first := Replay.keep_locator left mem l top pre
  have last := Replay.keep_locator right (first.mem mem) r top' pre'
  intro row rd
  have original := batch.inc _ _ ((batch.scrub.batch.lane _ _ n).1.trans rd)
  obtain ⟨_,lk,pin⟩ := pair.locator actual edit mv _ original
  obtain ⟨out,look,stable⟩ := (first.trans last) _ (eq.trans lk)
  refine ⟨_,look,?_⟩
  intro j ne
  by_cases one : j = 1
  · subst j
    refine Replay.both_stop left right mem l top r top' (row 1)
      (pair.left.stop_value rd) (pair.right.stop_value rd) ?_ _ look
    intro l' r' old read
    have st := pair.read_at_end (X:={v.addr})
      (Finset.singleton_subset_iff.mpr (Finmap.mem_keys.mpr wireLive))
      (Finset.disjoint_singleton_left.mpr (pair.left.off_stop actual edit mv l'))
      (Finset.disjoint_singleton_left.mpr (pair.right.off_stop actual edit mv r')) v.addr (by simp)
    exact congrFun (Option.some.inj (read.symm.trans (eq.trans (st.trans original)))) 1
  exact (stable _ ⟨one,ne⟩).trans (pin _ one)

theorem cache_after (mv : v ∈ job.data.all) : finalHeap.lookup v.cache = job.ext.lookup v.cache := by
  obtain ⟨middle,_,bridge,cut,renew⟩ := run.rows
  obtain ⟨s,t,z,sep,away⟩ := batch.duo actual edit w₀ e₀ pair bridge
  obtain ⟨u,left,right⟩ := z.results cut renew
  obtain ⟨d,n⟩ := side_of_all mv
  have key := limb_loc n (List.mem_cons.mpr (.inr List.mem_cons_self))
  have wireLive := batch.ext_in (Finmap.mem_keys.mp (bg.limbs_in d actual edit key))
  have full := Finmap.mem_keys.mp (prep_grows pair.r (prep_grows pair.l (Finmap.mem_keys.mpr wireLive)))
  have eq := batch.protected_row actual edit pair w₀ e₀ bridge full (.inl ⟨_,key⟩)
  have mem : v.cache ∈ middle := by rw [Finmap.mem_iff,eq];exact Finmap.mem_iff.mp full
  obtain ⟨old,clear⟩ := pair.left.cache_clear actual edit mv
  obtain ⟨old',clear'⟩ := pair.right.cache_clear actual edit mv
  have first := Replay.keep_outer left mem (fun n =>
    (Finset.mem_union.mp n).elim old (fun m => sep _ (Finmap.mem_keys.mp m) wireLive)) clear
  have next_ : v.cache ∈ u := by rw [Finmap.mem_iff,first];exact Finmap.mem_iff.mp mem
  have last := Replay.keep_outer right next_ (fun n =>
    (Finset.mem_union.mp n).elim old' (fun m => away _ (Finmap.mem_keys.mp m)
      (Finmap.mem_keys.mp (prep_grows pair.l (Finmap.mem_keys.mpr wireLive))))) clear'
  obtain ⟨_,lk,_⟩ := cache_fields job n
  have original := batch.inc _ _ ((batch.scrub.batch.lane _ _ n).2.trans lk)
  exact last.trans (first.trans (eq.trans ((pair.cache actual edit mv wireLive).trans
    (original.trans lk.symm))))

variable {left right : Word}

theorem links_after (clean : CutUndo.Cleaned job left right finalHeap k) :
    Indexing.Links job.data k := by
  refine ⟨fun d => (job.post.lanes d).unique,?_,?_⟩
  · intro d
    have trail {vs ys : List Loc} (eq : job.data.lane d = ys ++ vs) :
        DisjointCoreCreate.Mark.path k vs := by
      induction vs generalizing ys with
      | nil => trivial
      | cons v vs ih =>
        have mv : v ∈ job.data.all := inAll (b:=d) (by simp [eq])
        obtain ⟨_,lk,link,cache,_⟩ := loc_fields job eq
        obtain ⟨_,rd,fields⟩ := batch.path_after actual edit w₀ e₀ run mv _ lk
        exact ⟨⟨_,(clean.lanes actual edit mv).1.trans rd,(fields _ (by decide)).trans link,
          (fields _ (by decide)).trans cache⟩,ih (ys:=ys++[v]) (by simp [eq])⟩
    exact trail (ys:=[]) rfl
  intro v mv
  obtain ⟨_,rd,ptr⟩ := (Indexing.Links.front job.post.lanes).back v mv
  exact ⟨_,(clean.lanes actual edit mv).2.trans
    ((batch.cache_after actual edit w₀ e₀ run mv).trans rd),ptr⟩

end WiredBatch

end DCH.Unified.Merger.PhysMergerFinal.Finish
