module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.IndexCrossing
import Mathlib.Tactic

/-! Completeness and isolation of the two published lists of ordinary sites. -/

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

variable {beforeHeap : Heap} {ls rt : Tip.Register} {c : Cut} {z : Choice job d}
  {pair : Pair low_.blank high_.blank ⟨lane,wire.heap⟩}


open Indexing
open HitBalance (edge)
variable {σ : Loc → Loc} {keep : Bool → List SiteData}

namespace Indexing
variable {left right : Word}

variable {ids : List ℕ} {row : Row} {z y' : SiteData} {j : Job} {it : Item}
  {ss : List SiteData} {word : Word}

structure PlainImage (g : Heap) (sta change : List SiteData) : Prop where
  simple : ((sta ++ change).flatMap SiteData.ids).Nodup
  keys : ∀ i ∈ (sta ++ change).flatMap SiteData.ids, i ∈ g
  site : ∀ z ∈ sta ++ change, LinkedSite g z ∧ z.owner = none

theorem linked_body (a : LinkedSite h z) (hdr : Reads g z)
    (keep : ∀ i ∈ z.ids.tail, g.lookup i = h.lookup i) : LinkedSite g z := by
  refine ⟨hdr,(keep _ (by simp [SiteData.ids])).trans a.low,
    (keep _ (by simp [SiteData.ids])).trans a.high,?_,?_,a.closed,a.splitter⟩
  · intro l m
    refine (keep _ ?_).trans (a.lines l m)
    rcases m with m|m
    · rw [SiteData.ids,show z.lo.line = some l from m];simp
    rw [SiteData.ids,show z.hi.line = some l from m];simp
  intro i r rd
  refine (keep _ ?_).trans (a.tree _ _ rd)
  have mem := Finset.mem_toList.mpr (Finmap.mem_keys.mpr (Finmap.mem_of_lookup_eq_some rd))
  simp [SiteData.ids,mem]

theorem plain_image (edit : PerturbedEdit I K b p xs J G flip)
    (search : Bridge.Searches job events div)
    (geo : ∀ᶠ σ in levels, Emit.Occurrences events σ (painted σ I K) (painted σ J G))
    (pass : Passage first s y events div initial final work)
    (split : Split pass.result.heap (CrossingWire.eventHeap (emitted events)) archive) :
    PlainImage archive pass.result.sta pass.result.edit := by
  obtain ⟨g,sp,eq,nd,_⟩ := archives edit search geo pass
  rw [heap_eq] at sp
  obtain rfl := same_right sp split
  have keys (i) (m : i ∈ (pass.result.sta ++ pass.result.edit).flatMap SiteData.ids) :
      i ∈ g := by rwa [←Finmap.mem_keys,eq,List.mem_toFinset]
  refine ⟨nd,keys,?_⟩
  intro z m
  have carry (i) (n : i ∈ z.ids) : g.lookup i = pass.result.heap.lookup i := by
    obtain ⟨_,rd⟩ := Finmap.mem_iff.mp (keys _ (List.mem_flatMap.mpr ⟨_,m,n⟩))
    exact rd.trans ((swapSplit split).read rd).symm
  have site := pass.result.published.sites z m
  refine ⟨linked_body site ?_ (fun i n => carry _ (List.mem_of_mem_tail n)),?_⟩
  · obtain ⟨p,q,l,r,rd⟩ := site.header
    exact ⟨p,q,l,r,(carry _ (by simp [SiteData.ids])).trans rd⟩
  have mem := pass.result.weave.1.perm.mem_iff.mpr m
  have each {d} {rows : List (Bool × SiteData)} (a : Follows d rows)
      (m : z ∈ rows.map Prod.snd) : z.owner = none := by
    induction a with
    | done => contradiction
    | step free _ ih =>
      rcases List.mem_cons.mp m with rfl|m
      · exact free
      exact ih m
  exact each pass.result.follows mem

theorem PlainImage.body (a : PlainImage g sta change) (m : z ∈ sta ++ change)
    (n : i ∈ z.ids.tail) : i ∉ (sta ++ change).map SiteData.addr := by
  have nd := a.simple
  let all := sta ++ change
  change (all.flatMap SiteData.ids).Nodup at nd
  change z ∈ all at m
  change i ∉ all.map SiteData.addr
  clear_value all
  induction all with
  | nil => contradiction
  | cons u rest ih =>
    rw [List.flatMap_cons] at nd
    obtain ⟨head,tail,apart⟩ := List.nodup_append.mp nd
    have uq : u.ids = u.addr :: u.ids.tail := by simp [SiteData.ids]
    intro hit
    rcases List.mem_cons.mp m with rfl|m <;> rcases List.mem_cons.mp hit with eq|hit
    · rw [uq] at head
      exact (List.nodup_cons.mp head).1 (eq ▸ n)
    · exact apart _ (List.mem_of_mem_tail n) _ ((address_list _).subset hit) rfl
    · exact apart _ (by rw [uq];exact List.mem_cons_self) _
        (List.mem_flatMap.mpr ⟨_,m,List.mem_of_mem_tail n⟩) eq.symm
    exact ih tail m hit

end Indexing

end DCH.Unified.Merger.PhysMergerFinal.Finish
