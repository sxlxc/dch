module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.OpenOutside
public import DCH.Unified.Merger.PhysMergerFinal.Finish.OutlookStream
public import DCH.Unified.Merger.PhysMergerFinal.Finish.LedgerArchive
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

variable {first : First a target elapsed τ}

namespace Block
open DisjointCoreCreate Relabel Assemble
open EnclosedSpan

variable {r₀ : Frame (3+N)} {q : Routed r₀ y events div initial final s a elapsed work}
  {ctx : Context q} {c : Records q ctx} {ids : List ℕ} {rim : List Loc} {g k : Heap}
  {us vs left right : List SiteData} {l r : Bool}


namespace WingLedger

variable {tags : Links} {x : Data} {old rows : List SiteData}

private theorem rearrange (a b c d : List SiteData) :
    (a ++ b ++ (c ++ d)).Perm ((a ++ c) ++ (b ++ d)) := by
  simpa only [List.append_assoc] using
    (((List.perm_append_comm (l₁:=b) (l₂:=c)).append_right d).append_left a)

private theorem regroup (a b c : List SiteData) :
    (a ++ b ++ c).Perm (a ++ c ++ b) := by
  simp only [List.append_assoc]
  exact List.perm_append_comm.append_left _

private theorem partition (ss : List SiteData) :
    (Outlook.side ss false ++ Outlook.side ss true).Perm ss := by
  induction ss with
  | nil => exact .nil
  | cons z ss ih =>
    cases hp : z.polarity
    · simpa [Outlook.side,hp] using ih.cons z
    have step : (Outlook.side ss false ++ z :: Outlook.side ss true).Perm (z::ss) :=
      List.perm_middle.trans (ih.cons z)
    simpa [Outlook.side,hp] using step

def shared (q : Routed r₀ y events div initial final s a elapsed work) (ctx : Context q) :=
  (sta q ++ revised q) ++ (Archive.ordinary (ctx.bg.stock false) ++ Archive.ordinary (ctx.bg.stock true))

theorem previous (cut : Outlook.Expanded job ctx.bg.stock us left right vs l r)
    (eq : old.Perm (left ++ right)) :
    (q.pass.fresh.map (Selection.costView τ)).Perm
      ((shared q ctx ++ old).map (Selection.costView τ)) := by
  have part (d : Bool) : (Archive.ordinary (job.data.archive d)).Perm
      (Archive.ordinary (ctx.bg.stock d) ++ Outlook.side (left ++ right) d) := by
    apply (Outlook.outside cut.cut d).symm.trans
    apply List.Perm.trans _ ((cut.outside d).append_right _)
    simpa only [Outlook.side,List.filter_append,List.append_assoc] using
      regroup (Outlook.side us d) (Outlook.side left d ++ Outlook.side right d) (Outlook.side vs d)
  have outside : (Archive.ordinary job.data.both).Perm
      (Archive.ordinary (ctx.bg.stock false) ++ Archive.ordinary (ctx.bg.stock true) ++ old) := by
    have perm := ((part false).append (part true)).trans (rearrange _ _ _ _)
    rw [Data.both,Archive.ordinary,List.filter_append]
    exact perm.trans (((partition (left ++ right)).trans eq.symm).append_left _)
  rw [shared,List.append_assoc (sta q ++ revised q)]
  exact (q.pass.result.weave.1.perm.append outside).map _

private theorem value (τ : Params) (tags : Links) (z : SiteData) :
    Selection.costView τ (Incident.site tags z) = Selection.costView τ z := by
  apply Prod.ext
  · simp only [Selection.costView,siteReserve,Incident.site,List.length_map]
  ext v
  change v ∈ Second.marked τ [_] ↔ v ∈ Second.marked τ [z]
  simp [Selection.marked_iff,Incident.site,Incident.bound,Relabel.loc,Loc.eval]

theorem after (fc : Predict q c ids x tags)
    (alloc : Alloc q c k ids) (order : ctx.rows.Perm (revised q ++ rows)) :
    ((Archive.ordinary x.both).map (Selection.costView τ)).Perm
      ((shared q ctx ++ rows).map (Selection.costView τ)) := by
  have pair (d : Bool) :
      (Indexing.refresh tags (freshAt q ctx d ++ Archive.ordinary (ctx.bg.stock d))).Perm
        (Archive.ordinary (x.archive d)) := by
    rw [fc.archive d]
    exact Outlook.insert_rows (links:=tags) (pre:=[]) (post:=Archive.ordinary (ctx.bg.stock d))
      (kept:=ctx.bg.stock d) (fresh_freeAt q ctx d) (Assemble.owned q c _ alloc d) (by simp)
  have grouped : (freshAt q ctx false ++ freshAt q ctx true).Perm (sta q ++ ctx.rows) := by
    unfold freshAt plainSide
    split
    · rename_i e
      subst b
      exact List.perm_append_comm
    next e =>
      rw [ite_eq_left (by cases b <;> first | contradiction | rfl)]
  have joint : (Indexing.refresh tags
        ((freshAt q ctx false ++ Archive.ordinary (ctx.bg.stock false)) ++
         (freshAt q ctx true ++ Archive.ordinary (ctx.bg.stock true)))).Perm (Archive.ordinary x.both) := by
    rw [Indexing.refresh,List.map_append,Data.both]
    simp only [Archive.ordinary,List.filter_append]
    exact (pair false).append (pair true)
  have cost := joint.symm.map (Selection.costView τ)
  rw [Indexing.refresh,List.map_map,show Selection.costView τ ∘ Incident.site tags =
    Selection.costView τ from funext (value τ _)] at cost
  refine cost.trans (List.Perm.map _ ((rearrange _ _ _ _).trans ?_))
  have both : (freshAt q ctx false ++ freshAt q ctx true).Perm (sta q ++ revised q ++ rows) :=
    grouped.trans (by rw [List.append_assoc]; exact order.append_left _)
  exact (both.append_right _).trans (regroup _ _ _)

end WingLedger
end Block
end DCH.Unified.Merger.PhysMergerFinal.Finish
