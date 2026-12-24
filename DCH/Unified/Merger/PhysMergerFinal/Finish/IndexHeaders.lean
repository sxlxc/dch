module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.IndexOwnership
import Mathlib.Tactic

/-! Attaching site owners changes only header field five. Forward links and all descriptor fields remain available. -/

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

variable {ids : List ℕ} {row : Row} {z y' : SiteData} {j : Job} {it : Item}
  {ss : List SiteData} {word : Word}

structure Snapshot (plan : Plan) (h : Heap) (z : SiteData) : Prop where
  linked : LinkedSite h z
  forward : Retiring.Fields plan.frame h z.addr (· = 1)
  owner : Under h z

def Reads (h : Heap) (z : SiteData) :=
  ∃ p q l r, h.lookup z.addr = some (siteRow z p q l r)

theorem Reads.relink (o : Option ℕ) (w : Word) (j : Fin 10) (hj : j = 0 ∨ j = 1)
    (a : Reads h z) : Reads (updField h o j w) z := by
  obtain ⟨p,q,l,r,rd⟩ := a
  obtain ⟨u,lk,eq⟩ := SpineFront.read_update rd o j w
  refine ⟨u 0,u 1,l,r,lk.trans (congrArg some ?_)⟩
  funext i
  rcases hj with rfl|rfl <;> fin_cases i <;> first | rfl | (simp [eq]; rfl)

theorem Reads.link {s : FreshSites l} (a : Reads h z) : Reads (s.link h) z := by
  rw [FreshSites.link,BackPrep.linkHeap]
  split
  · exact a
  exact (a.relink _ _ 1 (.inr rfl)).relink _ _ 0 (.inl rfl)

theorem Reads.attach (a : Reads h z) : Reads (siteLinkHeap w e' h) z :=
  a.link.link

theorem side_read (ord : CrossingWire.ItemJobs x ps jobs) (frame : Heap) (m : z ∈ sideSites ps d) :
    ∃ j ∈ reheader frame jobs, j.site = z := by
  obtain ⟨it,mit,rfl⟩ := List.mem_map.mp m
  exact in_jobs ord frame (List.mem_filter.mp mit).1

theorem crossing_linked (p : Item) {o : OwnerRec}
    (header : Reads k (p.site.assign o))
    (lo : k.lookup p.site.lo.addr = some (boundRow p.site.lo))
    (hi : k.lookup p.site.hi.addr = some (boundRow p.site.hi))
    (lines : ∀ l, l ∈ p.site.lo.line ∨ l ∈ p.site.hi.line → k.lookup l.addr = some (lineRow l)) :
    LinkedSite k (p.site.assign o) := by
  refine ⟨header,lo,hi,lines,?_,rfl,CertRefine.SplitterIO.allBoth [],.inl ⟨rfl,rfl,rfl,rfl⟩⟩
  intro i r m
  simp [Item.site,CrossingWire.Edges.site,SiteData.assign] at m

theorem side_body (it : Item) (i : ℕ) (n : i ∈ it.site.ids)
    (no : i ≠ it.site.addr) : ∃ r ∈ it.body, r.1 = i := by
  have e : i ∈ it.body.map Prod.fst := by
    by_cases q : it.edges.east = true <;>
      simp [SiteData.ids,Item.site,CrossingWire.Edges.site,Item.body,CrossingWire.Edges.rows,q] at n no ⊢
    all_goals tauto
  exact List.mem_map.mp e

theorem off_header (mh : i ∈ sites jobs) (ord : CrossingWire.ItemJobs x ps jobs)
    (nd : (ps.flatMap Item.addrs).Nodup) (m : it ∈ ps) (n : i ∈ it.site.ids) :
    i = it.site.addr := by
  by_contra no
  obtain ⟨r,mr,rfl⟩ := side_body it i n no
  rw [ord.sites] at mh
  obtain ⟨q,mq,e⟩ := List.mem_map.mp mh
  exact CrossingWire.body_not_header nd m mq mr e.symm

theorem Allocated.image (a : Allocated job plan k archive boxes ids bg)
    (prep : Prepared plan) (m : ∃ j ∈ plan.jobs, j.site = it.site)
    (lo : k.lookup it.site.lo.addr = some (boundRow it.site.lo))
    (hi : k.lookup it.site.hi.addr = some (boundRow it.site.hi))
    (lines : ∀ l, l ∈ it.site.lo.line ∨ l ∈ it.site.hi.line → k.lookup l.addr = some (lineRow l)) :
    Snapshot plan k (allocated plan.jobs ids it.site) := by
  obtain ⟨under,_,p,q,lk,before⟩ := a.header m prep
  obtain ⟨j,_,i,_,_,_,eq⟩ := a.assignment m
  rw [eq] at under lk ⊢
  refine ⟨crossing_linked _ ⟨_,_,_,_,lk⟩ lo hi lines,?_,under⟩
  intro r rd
  cases Option.some.inj (rd.symm.trans before)
  exact ⟨_,lk,by rintro j rfl; rfl⟩

end Indexing

end DCH.Unified.Merger.PhysMergerFinal.Finish
