module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.LaneBlank
public import DCH.Unified.Merger.PhysMergerFinal.Finish.LaneTagged
import Mathlib.Tactic

/-! Which physical shortcut pointer survives the two releases. -/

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


open Slab
namespace Retiring
variable {m : TieBookWrapper.Mem} {o : Preparation (cutHeadField d) d m}
  {sd : Bool}
theorem Choice.Fits.locator_after (fit : Fits z.blank o)
    (chosen : Chosen ls rt beforeHeap z)
    (actual : Built job) (edit : PerturbedEdit I K b p xs J G flip)
    (mv : v ∈ job.data.lane sd) {u scratch : Heap} {j : Fin 10}
    (out : Slab.Result o.plan j (Replay.frame o.plan g (Replay.saved o) scratch) u)
    (miss : v.addr ∉ (Replay.saved o).keys ∪ scratch.keys)
    (rd : g.lookup v.addr = some r)
    (old : sd = d → r 7 = optPtr v.shortcut ∨ r 7 = .scalar 1) :
    ∃ s, u.lookup v.addr = some s ∧
      s 7 = if sd = d then clearWord (toRetire b d ls rt) (r 7) else r 7 := by
  have blank : o.plan.w.result.2 = [] := by rw [fit.plan.2.1];rfl
  have post : o.plan.hook.post ≠ some v.addr := by
    rw [fit.plan.2.2.2.1]
    intro eq
    obtain ⟨c,mc,key⟩ := List.mem_map.mp (List.mem_of_head? (show
      (z.right.map Cut.addr).head? = some v.addr from eq))
    exact (locator_off (surviving_shadow actual edit d) mv (List.Subset.refl _)).1
      (List.mem_flatMap.mpr ⟨c,by simp [z.pieces,mc],by simp [Cut.ids,key]⟩)
  obtain ⟨s,lk,eq⟩ := Replay.blank_read out blank miss (fit.locate actual edit (inAll mv)).2.1 rd
  refine ⟨s,lk,?_⟩
  simp +decide only [eq 7 (by decide),fit.plan.1,fit.plan.2.2.1,chosen.cuts,
    post,ite_false,and_true,and_false]
  by_cases mem : v.addr ∈ z.vs.map Loc.addr
  · obtain ⟨w,mw,e⟩ := List.mem_map.mp mem
    have n := (sub_lane z.span).subset mw
    have ss : sd = d := by
      rw [←Indexing.loc_side job mv,←Indexing.loc_side job n,
        Indexing.address_inj job (inAll n) (inAll mv) e]
    rw [ite_eq_left mem,ite_eq_left ss]
  rw [ite_eq_right mem]
  split
  next hd =>
    subst sd
    rcases old rfl with old|masked
    case inr => simp [masked,clearWord,retiredMark]
    rw [old]
    cases e : v.shortcut with
    | none => simp [clearWord,optPtr,retiredMark]
    | some i =>
      have off : i ∉ z.cs.map Cut.addr := by
        intro hit
        rcases chosen.focus with eq | ⟨_,c,l,r,mid,cs,id,span,_,n,_⟩
        · simp [eq,Choice.idle] at hit
        simp [cs] at hit
        have inMid := (n v).mpr ⟨mv,e.trans (congrArg some (hit.trans id))⟩
        exact mem (List.mem_map_of_mem (by simp [span,inMid] : v ∈ z.vs))
      rw [←chosen.cuts]
      simp [clearWord,optPtr,retiredMark,off]
  rfl

end Retiring

namespace WiredBatch
variable (batch : WiredBatch low_ high_ y events div archive u' g wire post boxes ps jobs bg)
  (actual : Start.Built job) (edit : PerturbedEdit I K b p xs J G flip)
  (w₀ : Fresh archive ps b false sta change wire w)
  (e₀ : Fresh archive ps b true sta change wire e')
  (run : WithCuts (proposal job events div jobs pair w e' win) qs rs finalHeap)
include batch actual edit w₀ e₀ run

theorem mark_after (low : Chosen ls rt beforeHeap low_) (high : Chosen ls rt beforeHeap high_)
    (mv : v ∈ job.data.lane d) (rd : job.ext.lookup v.addr = some r)
    (old : r 7 = optPtr v.shortcut ∨ r 7 = .scalar 1) :
    ∃ row, finalHeap.lookup v.addr = some row ∧
      row 7 = clearWord (toRetire b d ls rt) (r 7) := by
  obtain ⟨middle,_,bridge,cut,renew⟩ := run.rows
  obtain ⟨s,t,z,sep,away⟩ := batch.duo actual edit w₀ e₀ pair bridge
  obtain ⟨u,left,right⟩ := z.results cut renew
  have n := mv
  have key := limb_loc n List.mem_cons_self
  have wireLive := batch.ext_in (Finmap.mem_keys.mp (bg.limbs_in d actual edit key))
  have full := Finmap.mem_keys.mp (prep_grows pair.r (prep_grows pair.l (Finmap.mem_keys.mpr wireLive)))
  have eq := batch.protected_row actual edit pair w₀ e₀ bridge full (.inl ⟨_,key⟩)
  have mem : v.addr ∈ middle := by rw [Finmap.mem_iff,eq];exact Finmap.mem_iff.mp full
  obtain ⟨base,_,_⟩ := pair.left.locate actual edit (inAll mv)
  obtain ⟨base',_,_⟩ := pair.right.locate actual edit (inAll mv)
  have l : v.addr ∉ (Replay.saved pair.l).keys ∪ s.keys := fun n =>
    (Finset.mem_union.mp n).elim base (fun m => sep _ (Finmap.mem_keys.mp m) wireLive)
  have r : v.addr ∉ (Replay.saved pair.r).keys ∪ t.keys := fun n =>
    (Finset.mem_union.mp n).elim base' (fun m => away _ (Finmap.mem_keys.mp m)
      (Finmap.mem_keys.mp (prep_grows pair.l (Finmap.mem_keys.mpr wireLive))))
  have original := batch.inc _ _ ((batch.scrub.batch.lane _ _ n).1.trans rd)
  obtain ⟨_,lk,pin⟩ := pair.locator actual edit (inAll mv) _ original
  have pp := pin 7 (by decide)
  obtain ⟨m,lm,em⟩ := pair.left.locator_after low actual edit mv left l (eq.trans lk)
    (fun _ => by rw [pp];exact old)
  rw [pp] at em
  obtain ⟨z,lz,ez⟩ := pair.right.locator_after high actual edit mv right r lm
    (fun hd => by simp [em,hd];exact old)
  exact ⟨_,lz,by cases d <;> simpa [em] using ez⟩

end WiredBatch

end DCH.Unified.Merger.PhysMergerFinal.Finish
