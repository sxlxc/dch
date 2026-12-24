module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.SiteRetained
public import DCH.Unified.Merger.PhysMergerFinal.Finish.SiteConcrete
public import DCH.Unified.Merger.PhysMergerFinal.Finish.IndexOldBody
public import DCH.Unified.Merger.PhysMergerFinal.Finish.NormalIndex
import Mathlib.Tactic

/-! The owner, storage and linked row payloads are present on both fresh and retained sites. -/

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

variable {first : First a target elapsed τ}


namespace GraphRows
open SpineFront ArchivePath CutList Extract
variable {x : Data} {z : SiteData} {k g base : Heap} {tab : IncidentTable} {l r xs' : List ℕ}

open SpineFront.Crossing

open DisjointCoreCreate
open Indexing

theorem Concrete.kept (actual : Built job) (edit : PerturbedEdit I K b p xs J G flip)
    {d : Bool} (mz : z ∈ job.data.archive d) : Concrete job.ext z := by
  have current := job.post.residents d z mz
  have hdr := Indexing.Reads.kept actual edit mz
  have clear := Clear.retained actual edit mz
  rw [job.post.archive] at mz
  have m : z ∈ job.x.archive d := (List.mem_filter.mp mz).1
  have old := Log.both m
  obtain ⟨_,_,_,_,live,ov,_⟩ := job.post.indices
  refine ⟨⟨hdr,current.lo.2.1,current.hi.2.1,?_,current.stored,current.closed,current.tree⟩,
    clear,?_,((live.graph.resident d).trees _ m).2.2.2.2⟩
  · rintro l (m|m)
    · exact (current.lo.2.2 _ m).2.2.1
    exact (current.hi.2.2 _ m).2.2.1
  intro o mo
  have good : o ∉ damageOwners job.x job.lo job.a.pivot job.hi := by
    intro bad
    exact of_decide_eq_true (List.mem_filter.mp mz).2 (.inl (ownerSites_iff.mpr ⟨z,old,o,mo,bad,rfl⟩))
  rw [job.post.owners _ old _ mo good]
  exact own_initial live ov old o mo
theorem Concrete.after_margin (a : Finish.Margin.Scope job) {d : Bool}
    (mz : z ∈ job.data.archive d) (old : Concrete job.ext z)
    (remain : ∀ i ∈ z.ids, i ∈ a.ext) : Concrete a.ext z := by
  obtain ⟨_,_,sl⟩ := job.post.slab
  obtain ⟨_,_,_,_,live,_⟩ := job.post.indices
  have hit := Log.both mz
  have orig := (sites_sub job).subset hit
  have outside (i) (m : i ∈ z.ids) : i ≠ root := by
    intro eq
    have step := (List.mem_flatMap (f := SiteData.ids)).mpr ⟨z,orig,m⟩
    rw [eq] at step
    exact (List.nodup_cons.mp live.graph.unique).1 (List.mem_append_right _ step)
  have base (i) (m : i ∈ z.ids) : a.base.lookup i = job.ext.lookup i := by
    apply Finish.Margin.off_read a.retired
    rintro n
    obtain ⟨w,mw,iw⟩ := List.mem_flatMap.mp n
    exact ((a.domain i).mp (remain i m)).2
      (List.mem_flatMap.mpr ⟨w,mw,List.mem_of_mem_tail iw⟩)
  have tails (i) (n : i ∈ z.ids.tail) : a.ext.lookup i = job.ext.lookup i := by
    have m := List.mem_of_mem_tail n
    refine (a.cut.same _ (outside i m) ?_).trans (base i m)
    rw [ArchivePath.both_eq]
    exact Finish.Margin.disjoint_tails (List.nodup_append.mp (old_unique job)).2.1 hit n
  have hd := base z.addr List.mem_cons_self
  obtain ⟨g,proc,free⟩ := a.process
  obtain ⟨k,row,_,tr,eq⟩ := proc.log
  have lookup : a.ext.lookup z.addr = k.lookup z.addr := by
    have no := (a.cut.domain _).mp (remain _ List.mem_cons_self)
    rw [Finish.Margin.off_read free no.2,eq,Finmap.lookup_insert_of_ne _ (outside _ List.mem_cons_self)]
  have hdr : Indexing.Reads a.base z := by rw [Indexing.Reads,hd];exact old.linked.header
  obtain ⟨p₁,p₂,p₃,p₄,rd⟩ := hdr.gap.trail tr
  refine ⟨linked_body old.linked ⟨_,_,_,_,lookup.trans rd⟩ tails,?_,?_,old.vacant⟩
  · have clear : Clear a.base z := by unfold Clear;rw [hd];exact old.clear
    have path : ∃ inner, addresses job.x = a.l ++ (inner ++ a.r) := by
      rw [sl.interval,a.left,a.right]
      exact ⟨a.us.map SiteData.addr ++ ids job.rows ++ a.vs.map SiteData.addr, by simp⟩
    obtain ⟨inner,path⟩ := path
    intro own r lk
    exact (clear_gap clear (body_unique live.graph) orig path).trail tr own _ (lookup.symm.trans lk)
  intro o mo
  obtain ⟨_,rd,cols⟩ := old.own _ mo
  have m : o.addr ∈ z.ids.tail := by simp [SiteData.ids,show z.owner = some o from mo]
  exact ⟨_,(tails _ m).trans rd,cols⟩

end GraphRows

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


open ArchivePath (Both)
variable {ids : List ℕ} {tags : DisjointCoreCreate.Relabel.Links}
  {left right : Word}
  {westSite : FreshSites (bg.segment ps sta change false)}
  {eastSite : FreshSites (bg.segment ps sta change true)}

open GraphRows
namespace WiredBatch
variable (batch : WiredBatch low_ high_ y events div archive u' g wire post boxes ps jobs bg)
  (actual : Start.Built job) (edit : PerturbedEdit I K b p xs J G flip)
  (w₀ : Fresh archive ps b false sta change wire w)
  (e₀ : Fresh archive ps b true sta change wire e')
  (run : WithCuts (proposal job events div jobs pair w e' win) qs rs finalHeap)
  (clean : CutUndo.Cleaned job left right finalHeap k)
include batch actual edit w₀ e₀
variable {z₀ : SiteData}

include run clean in
theorem previous_data (ms : z₀ ∈ bg.stock d) (src_ : Concrete bg.ext z₀) : Concrete k z₀ := by
  have m := (bg.keep d).subset ms
  apply src_.move
  intro i n
  have hit := site_key (DisjointCoreCreate.Log.both m) n
  have old : i ∈ job.x.both.flatMap SiteData.ids :=
    ((sites_sub job).flatMap SiteData.ids).subset hit
  obtain ⟨_,_,_,_,live,_⟩ := job.post.indices
  have ne : i ≠ root := fun e => (List.nodup_cons.mp live.graph.unique).1
    (List.mem_append_right _ (e ▸ old))
  exact batch.legacy_lookup actual edit w₀ e₀ run clean (.inr old) (bg.site _ _ ms _ n (sites_live job hit)) ne

theorem fresh_data (prep : Prepared (proposal job events div jobs pair w e' win))
    (data : Allocated job (proposal job events div jobs pair w e' win) k archive boxes ids bg)
    (image : PlainImage archive sta change)
    (plain : ∀ z ∈ sta ++ change, Sound z)
    (m : z₀ ∈ assignedSide (proposal job events div jobs pair w e' win).jobs ids ps sta change b d) :
    Concrete k z₀ := by
  let plan := proposal job events div jobs pair w e' win
  have snap := (batch.new_rows actual edit w₀ e₀ data prep image d z₀ m).1
  refine ⟨snap.linked,?_,?_,?_⟩
  · intro own row lk
    rcases List.mem_append.mp m with m|m
    · exact (own (image.site _ (plain_mem m)).2).elim
    obtain ⟨v,mv,rfl⟩ := List.mem_map.mp m
    obtain ⟨it,mt,rfl⟩ := List.mem_map.mp mv
    obtain ⟨_,_,_,_,rd,_⟩ := data.header
      (in_jobs batch.order plan.frame (it:=it) (List.mem_filter.mp mt).1) prep
    cases Option.some.inj (lk.symm.trans rd)
    exact ⟨rfl,rfl⟩
  · exact fun o mo => ⟨_,snap.owner _ mo,fun _ _ _ => rfl⟩
  rcases List.mem_append.mp m with m|m
  · exact (plain _ (plain_mem m)).safe.flag
  obtain ⟨v,mv,rfl⟩ := List.mem_map.mp m
  obtain ⟨it,_,rfl⟩ := List.mem_map.mp mv
  exact ((Sound.wired it).allocate _ _).safe.flag

end WiredBatch

end DCH.Unified.Merger.PhysMergerFinal.Finish
