module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.OutlookCuts
public import DCH.Unified.Merger.PhysMergerFinal.Finish.IndexProjection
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
variable {g : Heap} {tags : Relabel.Links}

def pointer : Word → Option ℕ
  | .ptr i => some i
  | _ => none

def hits (g : Heap) (i : ℕ) (j : Fin 4) : Option ℕ :=
  (g.lookup i).bind fun row => pointer (row ⟨3+j.val,by omega⟩)

def refreshed (g : Heap) (c : Cut) := {c with hitSites := hits g c.addr}

def remaining (g : Heap) (job : Work root I J K G u b flip p xs h f src out)
    (ls rs : Tip.Register) (d : Bool) :=
  (job.data.cuts d).map (fun c => refreshed g (Relabel.cut (Excursion.tags ls rs) c))

theorem remaining_word (m : z ∈ remaining g job ls rs d) {row : TieBookWrapper.Row}
    (look : g.lookup z.addr = some row) (j : Fin 4) :
    z.hitSites j = pointer (row ⟨3+j.val,by omega⟩) := by
  obtain ⟨c,_,rfl⟩ := List.mem_map.mp m
  change g.lookup c.addr = _ at look
  simp [refreshed,hits,look,Relabel.cut]

theorem cut (_old : SpineFront.HistoricalTips job.x I K b) (left : Assessed job false ls) (right : Assessed job true rs)
    (mz : z ∈ remaining g job ls rs d) :
    ∃ c ∈ surviving job d, c.addr = z.addr ∧ Word.ptr c.addr ≠ ls 5 ∧ Word.ptr c.addr ≠ rs 5 := by
  obtain ⟨q,mq,rfl⟩ := List.mem_map.mp mz
  obtain ⟨a,ma,key,_⟩ := job.post.model.cuts _ _ mq
  exact ⟨a,ma,key.symm,by simp [left.nil],by simp [right.nil]⟩

variable {hist : Bool → List SiteData} {out' : List Loc}
  {pres : Option (Bool → List SiteData)}

def view (job : Work root I J K G u b flip p xs h f src out)
    (ls rs : Tip.Register) (g : Heap) (hist : Bool → List SiteData)
    (out' : List Loc) (pres : Option (Bool → List SiteData)) : Data where
  lane d := (job.data.lane d).map (loc (Excursion.tags ls rs))
  archive := hist
  cuts := remaining g job ls rs
  hull := out'
  jump := fun _ _ _ => none
  presentation := pres

theorem clean : (view job ls rs g hist out' pres).Unanchored := by
  intro v mv
  obtain ⟨q,mq,rfl⟩ : ∃ q ∈ job.data.all, loc (Excursion.tags ls rs) q = v := by
    apply List.mem_map.mp
    simpa only [Data.all,List.map_append,view] using mv
  rfl

theorem projection (old : SpineFront.HistoricalTips job.x I K b) (left : Assessed job false ls)
    (right : Assessed job true rs) :
    Indexing.Projection job (ls 5) (rs 5) (view job ls rs g hist out' pres)
      (loc (Excursion.tags ls rs)) :=
  ⟨fun _ => rfl,fun _ _ => rfl,fun _ _ => rfl,fun _ _ mz => cut old left right mz⟩

end Outlook

end DCH.Unified.Merger.PhysMergerFinal.Finish
