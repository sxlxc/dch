module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.IndexSurvey
import Mathlib.Tactic

/-! Each crossing accounts for the five wired rows and one new owner. The allocation list gives the exact IDs. -/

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

open DisjointCoreCreate
variable {tags : Relabel.Links}

theorem assigned_eq (a : Allocated job plan k archive boxes ids bg)
    (mj : j ∈ plan.jobs) (write : j.Written k i) :
    (allocated plan.jobs ids j.site).ids = (j.site.assign (j.owner i)).ids := by
  obtain ⟨j',_,i',_,site,wr,eq⟩ := a.assignment ⟨_,mj,rfl⟩
  have head := wr.2
  rw [site] at head
  have same : Word.ptr i' = Word.ptr i :=
    congrFun (Option.some.inj (head.symm.trans write.2)) 5
  obtain rfl := Word.ptr.inj same
  rw [eq]
  rfl

theorem point_keys (p : Item) (o : OwnerRec) :
    (p.site.assign o).ids.Perm (o.addr :: p.addrs) := by
  have perm (a b c d e i : ℕ) (eq : [a,b].Perm [d,e]) :
      [i,c,c+1,a,b,o.addr].Perm (o.addr :: [d,e,c,c+1,i]) := by
    have one : [i,c,c+1,a,b].Perm ([c,c+1,i] ++ [d,e]) :=
      (List.perm_middle (a:=i) (l₁:=[c,c+1]) (l₂:=[])).symm.append eq
    exact (List.perm_middle (l₁:=[i,c,c+1,a,b]) (l₂:=[])).trans
      ((one.trans List.perm_append_comm).cons _)
  cases eq : p.edges.east <;> simp [Item.site,Item.addrs,CrossingWire.Edges.rows,
    CrossingWire.Edges.site,SiteData.assign,SiteData.ids,eq]
  · exact perm _ _ _ _ _ _ (List.Perm.swap ..)
  exact perm _ _ _ _ _ _ (List.Perm.refl _)

theorem job_sites (ord : CrossingWire.ItemJobs x ps jobs) (h : Heap) :
    (reheader h jobs).map Job.site = ps.map Item.site := by
  induction ord with
  | nil => rfl
  | cons _ _ ih => exact congrArg (List.cons _) ih

theorem owner_ids (a : Allocated job plan k archive boxes ids bg)
    (match_ : plan.jobs.map Job.site = ps.map Item.site) :
    (((ps.map Item.site).map (allocated plan.jobs ids)).flatMap SiteData.ids).Perm
      (ids ++ ps.flatMap Item.addrs) := by
  suffices ∀ (js : List Job) (is_ : List ℕ) (qs : List Item),
      List.Forall₂ (fun (j : Job) i => j.Written k i) js is_ → js ⊆ plan.jobs →
      js.map Job.site = qs.map Item.site →
      (((qs.map Item.site).map (allocated plan.jobs ids)).flatMap SiteData.ids).Perm
        (is_ ++ qs.flatMap Item.addrs) from this _ _ _ a.writes (List.Subset.refl _) match_
  intro js is_ qs rows
  induction rows generalizing qs with
  | nil => cases qs <;> simp
  | @cons j i js is_ wr _ ih =>
    intro sub eq
    cases qs with
    | nil => contradiction
    | cons p qs =>
      obtain ⟨first,tail⟩ := List.cons.inj eq
      have one := assigned_eq a (sub List.mem_cons_self) wr
      rw [first] at one
      have next := ih qs (fun _ m => sub (.tail _ m)) tail
      simp only [List.map_cons,List.flatMap_cons,List.cons_append,one]
      apply ((point_keys p (j.owner i)).append next).trans
      apply List.Perm.cons i
      change (p.addrs ++ (is_ ++ qs.flatMap Item.addrs)).Perm _
      rw [←List.append_assoc,←List.append_assoc]
      exact List.perm_append_comm.append_right _

end Indexing

end DCH.Unified.Merger.PhysMergerFinal.Finish
