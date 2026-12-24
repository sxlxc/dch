module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.OrdinaryLift
public import DCH.Unified.Merger.PhysMergerFinal.Border.Stream
public import DCH.Unified.Merger.PhysMergerFinal.Border.Wings
import Mathlib.Tactic

/-! All retained stationary records have stable descriptors in the two old exterior wings. -/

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


open DisjointCoreCreate Relabel Refine
namespace ArchiveNames

variable {z : SiteData} {d : Bool} {e : BoundRec} {x x' : Data} {tags : Links}
  {v : Loc} {vs : List Loc} {w : Option Loc} {rt : Option ℕ} {c : Cut}


open Historical Exchange PhysMergerStep
open Launch (oldInner oldOuter edited family)
variable {S V T : Finset Point} {H : Finset Shortcut} {tab : CandidateTable S}
  {view : SpliceView} {l r : SiteEnd S V H} {high : Bool}

theorem old_site (m : z ∈ job.data.archive d) :
    z ∈ job.x.archive d ∧ z.addr ∉ (job.rows.map Prod.snd).map SiteData.addr := by
  rw [job.post.archive] at m
  obtain ⟨mz,keep⟩ := List.mem_filter.mp m
  exact ⟨mz,fun n => of_decide_eq_true keep (.inr n)⟩

theorem stable_record (s : Historical.Sites tab l r)
    (stable : ∀ a ∈ l :: s.records, StableEnd view a)
    {w : Exchange.Record tab V H} (m : w ∈ Exchange.inside s) :
    StableEnd view w.lo ∧ StableEnd view w.hi := by
  induction s with
  | done => contradiction
  | @step i j k cell rest ih =>
    have next : ∀ a ∈ j :: rest.records, StableEnd view a :=
      fun _ a => stable _ (.tail _ a)
    cases cell with
    | reverse => exact ih next m
    | forward =>
      rcases List.mem_cons.mp m with rfl|m
      · exact ⟨stable _ List.mem_cons_self,next _ List.mem_cons_self⟩
      exact ih next m

def AnchoredEnd (view : SpliceView) (S V : Finset Point) (H : Finset Shortcut)
    (τ : Params) (high : Bool) (e : BoundRec) :=
  ∃ a : SiteEnd S V H, e.matches τ high a ∧ StableEnd view a

theorem stationary_end (pass : Passage first s y events div initial final work)
    (m : z ∈ job.data.archive (!b)) (plain : z.owner = none) (high : Bool) :
    AnchoredEnd first.pass.ctx.view (oldInner job τ) (oldOuter job τ)
      (family job τ) τ high (boundary z high) := by
  obtain ⟨_,⟨win⟩⟩ := (Reverse.history first).window pass.result.op
  let ctx := first.pass.ctx
  let part := win.patch.old
  have sub : stream false ctx.rows ⊆ History.plain job.x (!b) := by
    obtain ⟨pre,post,h⟩ := ctx.source false
    change History.plain job.x (!b) = _ at h
    rw [h];exact fun _ n => List.mem_append_right _ (List.mem_append_left _ n)
  obtain ⟨pre,post,h,prior,after⟩ := Border.left_split ctx.w ctx.aligned sub
  obtain ⟨old,off⟩ := old_site m
  have mz : z ∈ History.plain job.x (!b) :=
    List.mem_filter.mpr ⟨Data.mem_serial.mpr old,by simp [plain]⟩
  have no : z ∉ stream false ctx.rows := by
    intro n
    obtain ⟨p,mem,eq⟩ := List.mem_map.mp n
    have mp := (List.mem_filter.mp mem).1
    rw [show ctx.rows = job.rows from first.pass.frontRows] at mp
    exact off (List.mem_map_of_mem (List.mem_map.mpr ⟨_,mp,eq⟩))
  change History.plain job.x (!b) = pre ++ (stream false ctx.rows ++ post) at h
  rw [h] at mz
  have stable := part.localPart.stable_wings ctx.fr.edit ctx.fr.left ctx.fr.right ctx.fr.oldGP
    ctx.fr.oldDis ctx.fr.apart
  obtain ⟨l,r⟩ := Border.guards ctx.fr part win.bracket.1 win.bracket.2
  rw [(Border.fringes part).1] at prior
  rw [(Border.fringes part).2] at after
  have use {i j : SiteEnd (oldInner job τ) (oldOuter job τ) (family job τ)} {table}
      (wing : Historical.Sites table i j)
      (ok : ∀ a ∈ i :: wing.records, StableEnd ctx.view a) {zs : List SiteData}
      (corr : List.Forall₂ (History.Corresponds τ) (Exchange.inside wing) zs)
      (mem : z ∈ zs) :
      AnchoredEnd ctx.view (oldInner job τ) (oldOuter job τ) (family job τ) τ high
        (boundary z high) := by
    obtain ⟨row,mm,hit⟩ := Seek.row_of corr mem
    have checked := stable_record wing ok mm
    cases high
    · exact ⟨_,hit.low,checked.1⟩
    exact ⟨_,hit.high,checked.2⟩
  rcases List.mem_append.mp mz with n|n
  · exact use part.front (stable.1 l) prior n
  exact use part.back (stable.2 r) after ((List.mem_append.mp n).resolve_left no)

end ArchiveNames
end DCH.Unified.Merger.PhysMergerFinal.Finish
