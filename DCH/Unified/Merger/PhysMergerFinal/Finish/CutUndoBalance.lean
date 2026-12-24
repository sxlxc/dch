module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.CutUndoScrub
import Mathlib.Tactic

/-! A saved route is precisely the old target of a removed shortcut hit. The writeback retains the old archive multiset outside the splice. -/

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
  {job : Start.Work root I J K G u b flip p xs h f src out}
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

open SpineFront ArchivePath TaggedLane CutList Extract Crossing Sweep
namespace CutUndo

variable {base old owned beforeHeap ext dst : Heap} {us : List Loc}
  {z : Loc} {lo hi : Loc} {rows : List (Bool × SiteData)} {ls rg : List ℕ}
  {mk : Anchors} {s₀ : SpineFront.Machine} {ws : Port → Word}

open FingerTree24Mut (Step)

variable {c : Cut} {m n : Store 80 10} {id : Fin 24}

variable {is : List (Fin 24)} {zs : List SiteData} {z' : SiteData} {reg : Regs}


variable {P Q : Predicate} {j : Fin 10} {addr : ℕ} {site key : Reg} {wrd : Word}
  {js : List (Fin 10)} {a₀ b₀ : Word} {hi_ : Bool}


variable {act : Act} {ops : List Act}

abbrev want (job : Work root I J K G u b flip p xs h f src out) :=
  Want job.x job.lo job.a.pivot job.hi (ids job.rows)

theorem queue_hit (job : Work root I J K G u b flip p xs h f src out)
    (mz : z' ∈ job.x.both) (kind : (z'.endAt hi_).kind = .established) (wanted : want job z'.addr) :
    z' ∈ job.rows.map Prod.snd := by
  obtain ⟨_,_,post⟩ := job.post.slab
  obtain ⟨_,_,_,live,_⟩ := post.input
  rcases wanted with owner|queue
  · obtain ⟨w,mw,o,own,_,eq⟩ := ownerSites_iff.mp owner
    obtain rfl := WindowQueue.site_inj live.graph mz mw eq
    obtain ⟨_,cert⟩ := post.logical.cert.exists
    obtain ⟨e,me⟩ : ∃ d, z' ∈ job.x.archive d :=
      (List.mem_append.mp mw).elim (fun m => ⟨false,m⟩) (fun m => ⟨true,m⟩)
    have no := Origins.ordinary cert.bare me (show OriginAt z' hi_ (z'.endAt hi_).vertex from ⟨kind,rfl⟩)
    rw [no] at own;contradiction
  obtain ⟨y,my,eq⟩ := List.mem_map.mp queue
  exact (WindowQueue.site_inj live.graph (post.plain _ my).1 mz eq) ▸ my

theorem route_hit (graph : Graph x root base) (mc : c ∈ x.cuts d) (mz : z' ∈ x.both)
    (hit : (z'.endAt hi_).hits c.edge) : route z' hi_ = some c.addr := by
  obtain ⟨_,l,el,u,eu,_,_,eq,_⟩ := hit
  have store : (z'.endAt hi_).stored x base := by
    obtain ⟨_,lo,hi⟩ := Scrubbing.site_old graph mz
    cases hi_ <;> assumption
  have nd := (List.nodup_append.mp (List.nodup_append.mp
    (List.nodup_cons.mp graph.unique).2).1).2
  subst u
  rcases (store.2.2 l el).2.2.2.1 with ⟨_,mem⟩|⟨q,mq,hit_,end_⟩
  · exact (nd.2 _ (List.mem_append_left _ (List.mem_append_right _
      (List.mem_map_of_mem (mem _ eu)))) _ (List.mem_flatMap.mpr
        ⟨_,Cut.both mc,by simp [Cut.ids]⟩) rfl).elim
  have e := Scrubbing.same_cut nd.1 (Cut.both mc) mq c.left.cache (by simp [Cut.ids])
    (by rcases end_ _ eu with e|e <;> simp [Cut.ids,e])
  subst q
  rw [route,show _ = some l from el,Option.bind_some,hit_]

theorem marks_iff (job : Work root I J K G u b flip p xs h f src out)
    (mc : c ∈ job.x.cuts d) (mi : i ∈ c.hitSites.read) :
    Marks job c.addr (.ptr i) ↔ want job i := by
  constructor
  · rintro ⟨z,mz,ptr,_⟩
    exact .inr (List.mem_map.mpr ⟨_,mz,(Word.ptr.inj ptr).symm⟩)
  intro wanted
  obtain ⟨_,_,post⟩ := job.post.slab
  obtain ⟨_,_,_,live,_⟩ := post.input
  obtain ⟨z,mz,rfl,high,hit⟩ := Scrubbing.end_hit ((live.hits.shortcut _ _ mc).mem_iff.mp mi)
  exact ⟨z,queue_hit job mz hit.1 wanted,rfl,high,route_hit live.graph mc mz hit⟩

theorem selection (actual : Start.Built job) :
    ∃ w : Store R_win 10, (∀ i, DisjointCoreWindow.selected w i ↔ want job i) ∧
      ∀ d, DisjointCoreWindow.exterior w (job.x.archive d) = job.data.archive d := by
  obtain ⟨_,_,edited,_⟩ := actual
  obtain ⟨_,_,_,_,_,_,_,_,_,_,log⟩ := edited.audit
  obtain ⟨_,y,regs,_,_,_,_,cover⟩ := log.events
  let m : Store R_win 10 := (⟨regs,y⟩ : ArchivePath.State).extend (fun _ : Fin spare => .nil)
  have same : (windowBank m).reg = regs := by unfold m windowBank;rw [Store.base_extend]
  have seen (i) : DisjointCoreWindow.selected m i ↔ Want job.x job.lo job.a.pivot job.hi (ids job.rows) i := by
    rw [←port_selection,same,cover]
  refine ⟨m,seen,?_⟩
  intro d
  rw [job.post.archive]
  unfold outerSites DisjointCoreWindow.exterior
  apply List.filter_congr
  intro z _;simp [seen]

theorem Cleaned.hits (a : Cleaned job a₀ b₀ g k) (actual : Start.Built job)
    (mc : c ∈ surviving job d) (no : Word.ptr c.addr ≠ a₀) (no' : Word.ptr c.addr ≠ b₀)
    (lk : g.lookup c.addr = some r)
    (before : ∀ i, r (cutFields i) = optPtr (c.hitSites i)) :
    ∃ q, k.lookup c.addr = some q ∧
      (Indexing.four cutFields q).Perm ((hitList (job.data.archive (!d)) c.edge).map Word.ptr) := by
  obtain ⟨w,sel,ext⟩ := selection actual
  obtain ⟨q,rd,tags⟩ := a.read _ _ lk
  have target : Targets job a₀ b₀ c.addr := ⟨no,no',d,c,mc,rfl⟩
  have fields (i) : q (cutFields i) = optPtr (omitHits w c.hitSites i) := by
    have f : cutFields i ∈ siteFields true := by fin_cases i <;> decide
    rw [tags,before]
    cases e : c.hitSites i with
    | none => simp [optPtr,omitHits,e,omitSite,Marks]
    | some l =>
      have mem : l ∈ c.hitSites.read :=
        List.mem_filterMap.mpr ⟨_,List.mem_ofFn.mpr ⟨_,rfl⟩,e⟩
      have same := marks_iff job (retained_mem.mp mc).1 mem
      by_cases yes : want job l <;>
        simp [optPtr,omitHits,e,omitSite,target,f,sel,same,yes]
  obtain ⟨_,_,post⟩ := job.post.slab
  obtain ⟨_,_,_,live,_⟩ := post.input
  refine ⟨_,rd,?_⟩
  rw [Indexing.four_read fields,←ext]
  exact (omitHits_exact w (live.hits.shortcut _ _ (retained_mem.mp mc).1)).map _

end CutUndo

end DCH.Unified.Merger.PhysMergerFinal.Finish
