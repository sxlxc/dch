module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.OpenLinks
public import DCH.Unified.Merger.PhysMergerFinal.Finish.OpenPathInputs
public import DCH.Unified.Merger.PhysMergerFinal.Finish.OpenSequence
import Mathlib.Tactic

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
set_option maxHeartbeats 230000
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

variable {first : First a target elapsed τ}

set_option maxRecDepth 16384
namespace Block
open DisjointCoreCreate Relabel
open ArchiveNames
open Assemble
variable {M γ : ℕ} {D : Directory} {k : ℕ} {r : Frame (A (3072+M))}
  {q : Routed r y events div initial final s a elapsed work}
  {ctx : Context q} {c : Records q ctx} {x : Data} {w : SpineBack.Window}
  {ids : List ℕ} {g t : Heap} {pre post : Bool → List SiteData} {rim : List Loc}

open Border.Sequence
variable {us vs : List SiteData} {a' : Body q c} {name : Name}

open GraphRows
namespace Provisional
variable {i : ℕ}


theorem legacy (sn : Block.Provisional a' D x name) (s : Booked D k q ctx)
    {d : Bool} {z : SiteData} (mem : z ∈ ctx.bg.stock d) (mi : i ∈ z.ids) :
    a'.run.base.lookup i = ctx.bg.ext.lookup i := by
  obtain ⟨lo,hi,lane,pair,w,e,wl,er,dis,win,read⟩ := c
  have l : lo = _ := a'.left
  have r : hi = _ := a'.right
  subst lo hi
  have m := site_key (Log.both ((ctx.bg.keep _).subset mem)) mi
  have old := ((Indexing.sites_sub job).flatMap SiteData.ids).subset m
  obtain ⟨_,_,_,_,live,_⟩ := job.post.indices
  have ne : i ≠ root := fun e => (List.nodup_cons.mp live.graph.unique).1
    (List.mem_append_right _ (e ▸ old))
  exact ctx.batch.legacy_lookup s.built s.edit wl er a'.run.rebuilt
    a'.run.scrubbed (.inr old) (ctx.bg.site _ _ mem _ mi (Indexing.sites_live job m)) ne

open BackPrep (FreshSites siteLinkHeap)

theorem High.link {l : DisjointCoreBack.Segment} {w : FreshSites l} {row : TieBookWrapper.Row}
    (a : High h i row) : High (w.link h) i row := by
  rw [FreshSites.link,BackPrep.linkHeap]
  split
  · exact a
  exact (a.patch _ 1 (by decide) _).patch _ 0 (by decide) _

theorem base_plain (a' : Body q c) (s : Booked D k q ctx) (live : i ∈ ctx.archive)
    {row} (lk : ctx.archive.lookup i = some row) : High a'.run.base i row := by
  obtain ⟨lo,hi,lane,pair,w,e,wl,er,dis,win,read⟩ := c
  have l : lo = _ := a'.left
  have r : hi = _ := a'.right
  subst lo hi
  have before : pair.r.output.heap.lookup i = ctx.archive.lookup i := by
    have inv := ctx.batch.after_.inventory
    have rd : ctx.wire.heap.lookup i = some _ := (swapSplit inv.split).read
      (TieBookWrapper.rightRead inv.disjoint ((swapSplit ctx.batch.after_.eventFrame).read
        (TieBookWrapper.leftRead lk)))
    exact (ctx.batch.rows s.built s.edit pair (aux_in (.inl live))).trans (rd.trans lk.symm)
  have after : a'.run.base.lookup i = (siteLinkHeap w e pair.r.output.heap).lookup i :=
    a'.alloc.static i (.inl live) (by
      rw [Records.plan,proposal,reheader_sites]
      exact fun hit => ctx.batch.outside live (ctx.batch.header_idx hit))
  have keep : High pair.r.output.heap i row := ⟨_,before.trans lk,fun _ _ => rfl⟩
  have dst : High (siteLinkHeap w e pair.r.output.heap) i row := keep.link.link
  unfold High
  rw [after]
  exact dst

theorem paths (sn : Block.Provisional a' D x name) (s : Booked D k q ctx)
    {left right leading trailing : List SiteData} {l r : Bool}
    (cut : Outlook.Expanded job ctx.bg.stock us left right vs l r)
    (rows : ctx.rows = leading ++ revised q ++ trailing)
    (input : Expanded.PathInputs q ctx us vs leading trailing)
    (sub : (expandedSlice q us leading trailing vs).full ⊆ x.both) :
    Extract.line (a'.sewn D name) ((us ++ vs).map SiteData.addr) ∧
    Extract.line (a'.sewn D name) ((leading ++ q.pass.result.fresh.map Prod.snd ++ trailing).map SiteData.addr) := by
  have cover := List.map_subset SiteData.addr sub
  have direct (xs : List SiteData) :
      (xs.map (Incident.site (relabel q))).map SiteData.addr = xs.map SiteData.addr :=
    Indexing.refresh_addr _ _
  simp only [Slice.full,expandedSlice,List.map_append,direct] at cover
  constructor
  · apply sn.line s input.previous
    · intro i m
      apply cover
      rw [List.map_append,List.mem_append] at m
      exact m.elim (List.mem_append_left _) (fun h => List.mem_append_right _ (List.mem_append_right _ h))
    intro i m
    obtain ⟨z,mz,rfl⟩ := List.mem_map.mp m
    have mm : z ∈ Outlook.side us z.polarity ++ Outlook.side vs z.polarity := by
      simp only [Outlook.side,←List.filter_append,List.mem_filter,beq_self_eq_true,and_true]
      exact mz
    have before := (cut.outside _).subset mm
    exact fun _ lk => ⟨_,(sn.legacy s (List.mem_filter.mp before).1 List.mem_cons_self).trans lk,fun _ _ => rfl⟩
  apply sn.line s input.inserted
  · intro i m
    apply cover
    rw [List.map_append,List.map_append] at m
    exact List.mem_append_right _ (List.mem_append_left _ m)
  intro i mi
  obtain ⟨z,mz,rfl⟩ := List.mem_map.mp mi
  have m : z ∈ sta q ++ ctx.rows := by
    rw [rows]
    have mid := q.pass.result.weave.1.perm
    simp only [List.mem_append] at mz ⊢
    rcases mz with (h|h)|h
    · exact .inr (.inl (.inl h))
    · exact (List.mem_append.mp (mid.subset h)).imp_right fun m => .inl (.inr m)
    exact .inr (.inr h)
  have live := s.valid.image.keys _ (List.mem_flatMap.mpr ⟨_,m,List.mem_cons_self⟩)
  exact fun _ lk => base_plain a' s live lk

end Provisional
end Block

end DCH.Unified.Merger.PhysMergerFinal.Finish
