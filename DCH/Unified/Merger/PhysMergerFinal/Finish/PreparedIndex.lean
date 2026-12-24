module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.PreparedCells
import Mathlib.Tactic

/-! Transport the incident table through preparations and header links. The index is identified by the lane address in field six. -/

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

theorem zero_index {o : Option ℕ} {j : Fin 10}
    (tag : j = 1 ∨ j = 2 ∨ j = 7) (old : h.lookup i = some (incidentRow idx)) :
    ∃ u, u.addr = idx.addr ∧ (updField h o j .nil).lookup i = some (incidentRow u) := by
  by_cases e : o = some i
  · subst o
    have rd := updField_lookup_self j .nil old
    rcases tag with rfl|rfl|rfl
    · refine ⟨{idx with contactRight := none},rfl,rd.trans (congrArg some ?_)⟩
      funext i;fin_cases i <;> rfl
    · refine ⟨{idx with sourceLeft := none},rfl,rd.trans (congrArg some ?_)⟩
      funext i;fin_cases i <;> rfl
    refine ⟨{idx with hitSites := ![idx.hitSites 0,none,idx.hitSites 2,idx.hitSites 3]},rfl,
      rd.trans (congrArg some ?_)⟩
    funext i;fin_cases i <;> rfl
  exact ⟨idx,rfl,(updField_lookup_ne _ _ e).trans old⟩

theorem prep_index {j : Fin 10} {m : TieBookWrapper.Mem}
    (a : Preparation j d m) (rd : m.heap.lookup i = some (incidentRow idx)) :
    ∃ u, u.addr = idx.addr ∧ a.output.heap.lookup i = some (incidentRow u) := by
  obtain ⟨_,split⟩ := a.heap_split
  rw [a.input.initial.eq] at rd
  by_cases inside : i ∈ a.retired
  · rw [Finmap.lookup_union_left inside] at rd
    obtain ⟨v,e,lk⟩ := zero_index (o:=(a.cs.map Cut.addr).getLast?) (j:=2) (.inr (.inl rfl)) rd
    obtain ⟨u,t,f⟩ := zero_index (o:=(a.cs.map Cut.addr).head?) (j:=7) (.inr (.inr rfl)) lk
    exact ⟨u,t.trans e,(swapSplit split).read (TieBookWrapper.leftRead f)⟩
  rw [Finmap.lookup_union_right inside] at rd
  obtain ⟨v,e,lk⟩ := zero_index (o:=laneTail a.vs) (j:=1) (.inl rfl) rd
  have off : i ∉ RenewPrep.detached a.retired a.cs := by
    rwa [←Finmap.mem_keys,RenewPrep.detached,updField_keys,updField_keys,Finmap.mem_keys]
  exact ⟨v,e,(swapSplit split).read ((Finmap.lookup_union_right off).trans lk)⟩

theorem WiredBatch.locator (a : WiredBatch low_ high_ y events div archive u' g wire post boxes ps jobs bg)
    (actual : Built job) (edit : PerturbedEdit I K b p xs J G flip)
    (pair : Pair west east ⟨lane,wire.heap⟩)
    (w₀ : Fresh archive ps b false sta change wire w)
    (e₀ : Fresh archive ps b true sta change wire e')
    (m : v ∈ job.data.all) (old : RoutedLoc wire.heap v idx) :
    ∃ u, u.addr = idx.addr ∧ RoutedLoc (siteLinkHeap w e' pair.r.output.heap) v u := by
  obtain ⟨d,md⟩ := Ticket.locate m
  obtain ⟨z,⟨r,rd,ptr,sig⟩,idxrd⟩ := (job.post.live d _ md).2
  have mark := a.inc _ _ ((a.scrub.batch.lane d v md).1.trans rd)
  obtain ⟨⟨_,old,ptr',cut⟩,lk⟩ := old
  cases Option.some.inj (old.symm.trans mark)
  have key := Word.ptr.inj (ptr'.symm.trans ptr)
  have in_ext : idx.addr ∈ bg.ext := key.symm ▸
    Finmap.mem_of_lookup_eq_some ((bg.index _ m z ⟨⟨_,rd,ptr,sig⟩,idxrd⟩).trans idxrd)
  obtain ⟨q,live,same⟩ := pair.locator actual edit m _ old
  obtain ⟨z₁,eq₁,lk⟩ := prep_index pair.l lk
  obtain ⟨z₂,eq₂,lk⟩ := prep_index pair.r lk
  have addr := eq₂.trans eq₁
  refine ⟨z₂,addr,⟨q,(a.keep_ext w₀ e₀ (bg.addr actual edit md)).trans live,?_,?_⟩,?_⟩
  · rw [addr];exact (same 6 (by decide)).trans ptr'
  · rw [same 7 (by decide)];exact cut
  rw [addr]
  exact (a.keep_ext w₀ e₀ in_ext).trans lk

theorem WiredBatch.table (a : WiredBatch low_ high_ y events div archive u' g wire post boxes ps jobs bg)
    (actual : Built job) (edit : PerturbedEdit I K b p xs J G flip)
    (pair : Pair west east ⟨lane,wire.heap⟩)
    (w₀ : Fresh archive ps b false sta change wire w)
    (e₀ : Fresh archive ps b true sta change wire e')
    (source : JobTable job.data wire.heap tab jobs) :
    let frame := siteLinkHeap w e' pair.r.output.heap
    ∃ t, JobTable job.data frame t (reheader frame jobs) ∧
      ∀ v ∈ job.data.all, (t v).addr = (tab v).addr := by
  intro frame
  have any (v : Loc) : ∃ u, u.addr = (tab v).addr ∧
      (v ∈ job.data.all → RoutedLoc frame v u) := by
    by_cases m : v ∈ job.data.all
    · obtain ⟨u,eq,ok⟩ := a.locator actual edit pair w₀ e₀ m (source.rows v m)
      exact ⟨u,eq,fun _ => ok⟩
    exact ⟨_,rfl,fun n => (m n).elim⟩
  choose t eq good using any
  have transfer {i} (ok : OutsideTable job.data tab i) : OutsideTable job.data t i :=
    fun v m => by rw [eq];exact ok _ m
  refine ⟨t,⟨good,fun v m => ⟨(source.loc _ m).1,transfer (source.loc _ m).2⟩,?_,?_⟩,
    fun _ _ => eq _⟩
  · intro v mv;rw [eq];exact source.index v mv
  intro j m
  obtain ⟨i,mi,rfl⟩ := List.mem_map.mp m
  obtain ⟨sub,l,r,off⟩ := source.jobs i mi
  exact ⟨sub,transfer l,transfer r,off⟩

end DCH.Unified.Merger.PhysMergerFinal.Finish
