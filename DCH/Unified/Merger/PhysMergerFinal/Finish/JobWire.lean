module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.WireAfterScrub
public import DCH.Unified.Merger.PhysMergerFinal.Ticket.Realized
import Mathlib.Tactic

/-! The two cut walks leave tagged search rows in place. Lane locators and their incident tables yield a concrete assignment for installation. -/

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

namespace Retiring
theorem Effect.incident (a : Effect h g cs) (old : h.lookup i = some (incidentRow idx)) :
    ∃ u, u.addr = idx.addr ∧ g.lookup i = some (incidentRow u) := by
  by_cases m : i ∈ cs.map Cut.addr
  · obtain ⟨r,rd,lk⟩ := a.on_ i m
    cases Option.some.inj (rd.symm.trans old)
    refine ⟨{idx with hitSites := ![idx.hitSites 0,idx.hitSites 1,none,none]},rfl,
      lk.trans (congrArg some ?_)⟩
    funext j;fin_cases j <;> rfl
  exact ⟨_,rfl,(a.off _ m).trans old⟩

theorem Effect.stable (a : Effect h g cs) (old : h.lookup i = some r) (keep : clear r = r) :
    g.lookup i = some r := by
  by_cases m : i ∈ cs.map Cut.addr
  · obtain ⟨_,rd,lk⟩ := a.on_ i m
    cases Option.some.inj (rd.symm.trans old)
    rwa [keep] at lk
  exact (a.off _ m).trans old

theorem node_info (m : v ∈ job.data.lane d) :
    ∃ r, job.ext.lookup v.node = some r ∧ r 0 = .scalar v.point.pt.1 ∧ clear r = r := by
  obtain ⟨l,t,shape⟩ := List.append_of_mem m
  obtain ⟨_,_,_,_,lk⟩ := TaggedLane.read (job.post.tagged _) shape
  refine ⟨_,lk,rfl,?_⟩
  funext j;fin_cases j <;> rfl

theorem Batch.node (a : Batch low_ high_ g bg) (m : i ∈ nodes job.data d) :
    g.lookup i = job.ext.lookup i ∧ ∃ t r, g.lookup i = some r ∧ r 0 = .scalar t := by
  obtain ⟨v,mv,rfl⟩ := List.mem_map.mp m
  obtain ⟨r,read,tag,stable⟩ := node_info mv
  obtain ⟨_,west,east⟩ := a.changes
  have lk := east.stable (west.stable ((bg.nodes _ (by exact (show v ∈ job.data.all from by cases d <;> simp [Data.all,mv]))).trans read) stable) stable
  exact ⟨lk.trans read.symm,_,r,lk,tag⟩

theorem Batch.index (a : Batch low_ high_ g bg) (m : v ∈ job.data.all) :
    ∃ u, RoutedLoc g v u := by
  obtain ⟨d,md⟩ := Ticket.locate m
  obtain ⟨z,⟨r,rd,ptr,cut⟩,old⟩ := (job.post.live d v md).2
  obtain ⟨_,west,east⟩ := a.changes
  obtain ⟨u,h₁,lk⟩ := west.incident ((bg.index _ m _ ⟨⟨r,rd,ptr,cut⟩,old⟩).trans old)
  obtain ⟨q,h₂,lk⟩ := east.incident lk
  have eq := h₂.trans h₁
  exact ⟨q,⟨r,(a.lane d v md).1.trans rd,by rw [eq];exact ptr,cut.imp_right And.left⟩,by rw [eq];exact lk⟩

theorem Batch.indexed (a : Batch low_ high_ g bg) :
    ∃ tab : IncidentTable, ∀ v ∈ job.data.all, RoutedLoc g v (tab v) := by
  have full (v : Loc) : ∃ u, v ∈ job.data.all → RoutedLoc g v u := by
    by_cases m : v ∈ job.data.all
    · obtain ⟨q,ok⟩ := a.index m
      exact ⟨q,fun _ => ok⟩
    exact ⟨.blank 0,fun n => (m n).elim⟩
  choose t ht using full
  exact ⟨t,ht⟩

theorem Batch.loc (a : Batch low_ high_ g bg)
    (indexed : ∀ v ∈ job.data.all, RoutedLoc g v (tab v))
    (m : v ∈ job.data.all) :
    Away job.data v.addr ∧ OutsideTable job.data tab v.addr := by
  obtain ⟨d,md⟩ := Ticket.locate m
  obtain ⟨r,rd,head,bit,_⟩ := job.post.nodes d v md
  have lk := (a.lane d v md).1.trans rd
  constructor
  · intro b n
    obtain ⟨_,t,read,tag⟩ := (a.node n).2
    cases Option.some.inj (read.symm.trans lk)
    rw [head] at tag
    cases eq : v.base <;> simp [eq,optPtr] at tag
  intro z n eq
  have old := (indexed _ n).record
  rw [eq] at old
  cases Option.some.inj (lk.symm.trans old)
  change optPtr (tab z).originLeftSite = TieBookWrapper.bit d at bit
  cases h : (tab z).originLeftSite <;> simp [h,optPtr,TieBookWrapper.bit] at bit

theorem Batch.index_off (a : Batch low_ high_ g bg)
    (indexed : ∀ v ∈ job.data.all, RoutedLoc g v (tab v))
    (m : v ∈ job.data.all) : Away job.data (tab v).addr := by
  intro b n
  obtain ⟨_,_,read,tag⟩ := (a.node n).2
  cases Option.some.inj (read.symm.trans (indexed _ m).record)
  change optPtr (tab v).contactLeft = _ at tag
  cases h : (tab v).contactLeft <;> simp [h,optPtr] at tag

end Retiring

theorem WiredBatch.wiring (a : WiredBatch low_ high_ y events div archive u' g wire post boxes ps jobs bg) :
    Tracks job.data job.data.jump wire.heap ∧ Wiring job.data wire.heap (emitted events) jobs := by
  have original : Tracks job.data job.data.jump job.ext := by
    refine ⟨job.post.tagged,?_⟩
    intro c d ne i m n
    have e : c = !d := by cases c <;> cases d <;> first | rfl | contradiction
    subst c
    obtain ⟨v,mv,rfl⟩ := List.mem_map.mp m
    obtain ⟨z,mz,eq⟩ := List.mem_map.mp n
    exact Ticket.different job.post.lanes job.post.tagged mv mz eq.symm
  have batch := a.scrub.batch
  have ext : SymbolicCreate.HeapSub g (wireFrame archive g f) := by
    intro i r rd
    have live : i ∈ g ∪ f := Finmap.mem_union.mpr (.inl (Finmap.mem_of_lookup_eq_some rd))
    rw [wireFrame,Finmap.lookup_union_right (fun m => a.scrub.after_.blocks _ m live)]
    exact TieBookWrapper.leftRead rd
  obtain ⟨table,indexed⟩ := batch.indexed
  refine ⟨original.move ?_,a.after_.wiring a.order ?_ ?_ (fun _ => batch.loc indexed)
    (fun _ => batch.index_off indexed)⟩
  · intro d i m
    obtain ⟨_,_,lk,_⟩ := (batch.node m).2
    exact (a.inc _ _ lk).trans (lk.symm.trans (batch.node m).1)
  · intro d i m
    obtain ⟨_,_,lk,_⟩ := (batch.node m).2
    exact Finmap.mem_of_lookup_eq_some (ext _ _ lk)
  intro v m
  obtain ⟨⟨_,lk,ptr,cut⟩,rd⟩ := indexed v m
  exact ⟨⟨_,ext _ _ lk,ptr,cut⟩,ext _ _ rd⟩

end DCH.Unified.Merger.PhysMergerFinal.Finish
