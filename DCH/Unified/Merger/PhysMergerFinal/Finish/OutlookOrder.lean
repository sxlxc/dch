module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.OutlookData
public import DCH.Unified.Merger.PhysMergerFinal.Finish.IndexNames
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

namespace Outlook
open Stationary (Assessed)
open Shorten (action revise reviseSide revised move)
open Tip (Register)
open Retiring (selected surviving)
variable {d e : Bool} {ls rs bank : Tip.Register}
  {c z : Cut} {x : Data} {i : ℕ}

open DisjointCoreCreate Relabel
variable {hist : Bool → List SiteData} {out' : List Loc} {g : Heap}
  {packet : Bool → List SiteData} {ss us : List SiteData}

def file (hist packet : Bool → List SiteData) (d : Bool) :=
  packet d ++ (hist d).filter (fun z => !z.owner.isNone)

theorem ordered (perm : (packet d).Perm (Archive.ordinary (hist d))) :
    (file hist packet d).Perm (hist d) :=
  (perm.append_right _).trans (List.filter_append_perm _ _)

theorem ordinary (perm : (packet d).Perm (Archive.ordinary (hist d))) :
    History.plain (view job ls rs g hist out' (some (file hist packet))) d = packet d := by
  have kept : (packet d).filter (fun z => z.owner.isNone) = packet d :=
    List.filter_eq_self.mpr (fun _ mz => (List.mem_filter.mp (perm.subset mz)).2)
  have empty : ((hist d).filter (fun z => !z.owner.isNone)).filter
      (fun z => z.owner.isNone) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro z mz bad
    have h := (List.mem_filter.mp mz).2
    rw [bad] at h
    contradiction
  change ((match some (file hist packet) with
    | none => hist d
    | some a => if (a d).Perm (hist d) then a d else hist d).filter
        fun z => z.owner.isNone) = packet d
  simp only [ite_eq_left (ordered perm)]
  simp only [file,List.filter_append,kept,empty,List.append_nil]

theorem perm_plain (x : Data) (d) :
    (History.plain x d).Perm (Archive.ordinary (x.archive d)) :=
  (x.serial_perm d).filter _

theorem refresh_ordinary (links : Relabel.Links) (ss : List SiteData) :
    Archive.ordinary (Indexing.refresh links ss) =
      Indexing.refresh links (Archive.ordinary ss) := by
  simp [Archive.ordinary,Indexing.refresh,List.filter_map,Function.comp_def,Incident.site]

theorem insert_rows {pre post fresh kept cross : List SiteData} {links : Relabel.Links}
    (free : ∀ z ∈ fresh, z.owner = none)
    (marked : ∀ z ∈ cross, z.owner ≠ none)
    (outside : (pre ++ post).Perm (Archive.ordinary kept)) :
    (Indexing.refresh links (pre ++ (fresh ++ post))).Perm
      (Archive.ordinary (Indexing.refresh links (fresh ++ cross) ++ Indexing.refresh links kept)) := by
  have found : Archive.ordinary (fresh ++ cross) = fresh := by
    rw [Archive.ordinary,List.filter_append,List.filter_eq_self.mpr (by simpa using free),
      List.filter_eq_nil_iff.mpr (by simpa using marked),List.append_nil]
  have join : (pre ++ (fresh ++ post)).Perm (fresh ++ Archive.ordinary kept) := by
    rw [←List.append_assoc]
    exact ((List.perm_append_comm).append_right _).trans
      (by rw [List.append_assoc];exact outside.append_left _)
  rw [Archive.ordinary,List.filter_append]
  change List.Perm _ (Archive.ordinary (Indexing.refresh links (fresh ++ cross)) ++
    Archive.ordinary (Indexing.refresh links kept))
  rw [refresh_ordinary,refresh_ordinary,found]
  simpa [Indexing.refresh] using join.map (Incident.site links)

end Outlook

end DCH.Unified.Merger.PhysMergerFinal.Finish
