module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.LaneBlank
public import DCH.Unified.Merger.PhysMergerFinal.Finish.LaneCells
import Mathlib.Tactic

/-! Replay an empty replacement on surviving shortcut cells and their two point copies. -/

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


namespace Retiring
variable {m : TieBookWrapper.Mem} {o : Preparation (cutHeadField d) d m}
  {sd : Bool}

theorem cut_pair {other : Cut} (mc : c ∈ surviving job sd)
    (mz : other ∈ surviving job d) (mi : i ∈ c.ids) (mj : i ∈ other.ids) :
    c = other ∧ sd = d := by
  obtain ⟨_,_,_,_,live,_⟩ := job.post.indices
  have nd := (List.nodup_append.mp (List.nodup_append.mp
    (List.nodup_cons.mp live.graph.unique).2).1).2.1
  have old := (CutList.retained_mem.mp mc).1
  have old' := (CutList.retained_mem.mp mz).1
  obtain rfl := Scrubbing.same_cut nd (Cut.both old) (Cut.both old') i mi mj
  exact ⟨rfl,SpineFront.cut_side live.graph old (List.mem_map_of_mem old')⟩

theorem cut_key (mc : c ∈ surviving job sd)
    (mi : i ∈ c.ids) (miss : c.addr ∉ z.cs.map Cut.addr) : i ∉ z.cs.flatMap Cut.ids := by
  intro hit
  obtain ⟨q,mq,key⟩ := List.mem_flatMap.mp hit
  obtain rfl := (cut_pair mc (z.inc mq) mi key).1
  exact miss (List.mem_map_of_mem mq)

def rewriteCut (e : Slab.Hook) (i : ℕ) (r : Row) : Row :=
  fun j => if e.post = some i ∧ j = 7 then optPtr e.pre else
    if e.pre = some i ∧ j = 2 then optPtr e.post else r j

theorem rewrite_keep (sel : Choice job d) (mc : c ∈ surviving job sd)
    (mi : i ∈ c.ids) (other : i ≠ c.addr ∨ sd ≠ d) :
    rewriteCut sel.entry i r = r := by
  have off (q) (n : q ∈ surviving job d) (hit : q.addr = i) : False := by
    obtain ⟨eq,side⟩ := cut_pair mc n mi (hit ▸ List.mem_cons_self)
    exact other.elim (fun h => h (hit.symm.trans (congrArg Cut.addr eq.symm))) (fun h => h side)
  have pre : sel.entry.pre ≠ some i := by
    intro e
    obtain ⟨q,n,h⟩ := List.mem_map.mp (List.mem_of_getLast?
      (show (sel.left.map Cut.addr).getLast? = some i from e))
    exact off q (by simp [sel.pieces,n]) h
  have post : sel.entry.post ≠ some i := by
    intro e
    obtain ⟨q,n,h⟩ := List.mem_map.mp (List.mem_of_head?
      (show (sel.right.map Cut.addr).head? = some i from e))
    exact off q (by simp [sel.pieces,n]) h
  funext j
  simp [rewriteCut,pre,post]

theorem Choice.Fits.cut_free (fit : Fits z.blank o)
    (actual : Built job) (edit : PerturbedEdit I K b p xs J G flip)
    (mc : c ∈ surviving job sd) (mi : i ∈ c.ids)
    (miss : c.addr ∉ z.cs.map Cut.addr) :
    i ∉ (Replay.saved o).keys ∧ i ∉ o.writeRows ∧
      o.plan.stop ≠ some i ∧ o.plan.hook.root ≠ i ∧ i ∉ o.plan.vs.map Loc.addr := by
  have off := cut_key mc mi miss
  have no : i ∉ z.cs.map Cut.addr := fun m => off ((Cut.addr_sub _).subset m)
  have free : i ∉ z.vs.map Loc.addr := by
    intro m
    obtain ⟨v,mv,rfl⟩ := List.mem_map.mp m
    exact (locator_off (surviving_shadow actual edit sd) ((sub_lane z.span).subset mv)
      (List.Subset.refl _)).1 (List.mem_flatMap.mpr ⟨_,mc,mi⟩)
  have away : root ≠ i := by
    obtain ⟨_,deck,_⟩ := surviving_shadow actual edit sd
    intro eq
    apply (List.nodup_cons.mp deck.distinct).1
    apply List.mem_flatMap.mpr
    exact ⟨_,mc,eq.symm ▸ mi⟩
  have stop : (z.vs.map Loc.addr).getLast? ≠ some i := fun h => free (List.mem_of_getLast? h)
  rw [Replay.saved_keys,fit.retired,Slab.Plan.stop,fit.plan.1,fit.plan.2.2.2.1]
  refine ⟨by simpa using off,?_,stop,away,free⟩
  intro hit
  simp only [Preparation.writeRows,fit.retired,fit.vertices,laneTail,List.mem_toFinset,
    List.mem_append,Option.mem_toList] at hit
  rcases hit with (e|e)|e
  · exact no (List.mem_of_head? e)
  · exact no (List.mem_of_getLast? e)
  exact stop e

theorem rewrite_one {h g x y : Heap} {p : Slab.Plan} {j : Fin 10}
    (result : Slab.Result p j (Replay.frame p h x y) g)
    (blank : p.w.result.2 = []) (off : i ∉ x.keys ∪ y.keys)
    (top : p.hook.root ≠ i) (stop : p.stop ≠ some i) (lane : i ∉ p.vs.map Loc.addr)
    {hook : Slab.Hook} (eq : p.hook = hook) (rd : h.lookup i = some r) :
    g.lookup i = some (rewriteCut hook i r) := by
  obtain ⟨q,lk,fields⟩ := Replay.blank_read result blank off top rd
  obtain ⟨_,rd',_,one⟩ := Replay.payload_read result rd off top
  cases Option.some.inj (lk.symm.trans rd')
  subst hook
  rw [lk];apply congrArg some;funext k
  by_cases e : k = 1
  · subst k;simpa +decide [rewriteCut,stop] using one
  rw [fields k e,ite_eq_right (show ¬ (i ∈ p.vs.map Loc.addr ∧ k = 7) from fun h => lane h.1)]
  rfl

end Retiring
namespace WiredBatch

variable (batch : WiredBatch low_ high_ y events div archive u' g wire post boxes ps jobs bg)
  (actual : Start.Built job) (edit : PerturbedEdit I K b p xs J G flip)
  (w₀ : Fresh archive ps b false sta change wire w)
  (e₀ : Fresh archive ps b true sta change wire e')
  (left : Chosen ls rt beforeHeap low_) (right : Chosen ls rt beforeHeap high_)
  (run : WithCuts (proposal job events div jobs pair w e' win) qs rs finalHeap)
include batch actual edit w₀ e₀ left right run


theorem retained (mc : c ∈ surviving job d) (no : Word.ptr c.addr ≠ ls 5)
    (no' : Word.ptr c.addr ≠ rt 5) (mi : i ∈ c.ids) (rd : job.ext.lookup i = some r) :
    finalHeap.lookup i = some (rewriteCut high_.entry i (rewriteCut low_.entry i r)) := by
  obtain ⟨middle,_,bridge,cut,renew⟩ := run.rows
  obtain ⟨s,t,z,sep,away⟩ := batch.duo actual edit w₀ e₀ pair bridge
  obtain ⟨u,first,last⟩ := z.results cut renew
  obtain ⟨old,lwrite,lstop,ltop,lvs⟩ := pair.left.cut_free actual edit mc mi (left.off no no')
  obtain ⟨old',rwrite,rstop,rtop,rvs⟩ := pair.right.cut_free actual edit mc mi (right.off no no')
  have lo := cut_key mc mi (left.off no no')
  have hi := cut_key mc mi (right.off no no')
  have read := batch.inc _ _ ((batch.scrub.batch.away
    (fun hit => lo ((Cut.addr_sub _).subset hit))
    (fun hit => hi ((Cut.addr_sub _).subset hit))).trans ((bg.cut d c mc i mi).trans rd))
  have wireLive := Finmap.mem_of_lookup_eq_some read
  have before := Finmap.mem_keys.mp (prep_grows pair.l (Finmap.mem_keys.mpr wireLive))
  have still := Finmap.mem_keys.mp (prep_grows pair.r (Finmap.mem_keys.mpr before))
  have same := batch.protected_row actual edit pair w₀ e₀ bridge still
    (.inl ⟨_,limb_cut mc mi⟩)
  have st := pair.read_at_end (X:={i})
    (Finset.singleton_subset_iff.mpr (Finmap.mem_keys.mpr wireLive))
    (Finset.disjoint_singleton_left.mpr lwrite)
    (Finset.disjoint_singleton_left.mpr rwrite) i (by simp)
  have initial := same.trans (st.trans read)
  have l : i ∉ (Replay.saved pair.l).keys ∪ s.keys := fun n =>
    (Finset.mem_union.mp n).elim old (fun m => sep _ (Finmap.mem_keys.mp m) wireLive)
  have r' : i ∉ (Replay.saved pair.r).keys ∪ t.keys := fun n =>
    (Finset.mem_union.mp n).elim old' (fun m => away _ (Finmap.mem_keys.mp m) before)
  have blank : pair.l.plan.w.result.2 = [] :=
    congrArg (fun w : Renew.Window => w.result.2) pair.left.plan.2.1
  have blank' : pair.r.plan.w.result.2 = [] :=
    congrArg (fun w : Renew.Window => w.result.2) pair.right.plan.2.1
  exact rewrite_one last blank' r' rtop rstop rvs pair.right.plan.2.2.2.1
    (rewrite_one first blank l ltop lstop lvs pair.left.plan.2.2.2.1 initial)

end WiredBatch

end DCH.Unified.Merger.PhysMergerFinal.Finish
