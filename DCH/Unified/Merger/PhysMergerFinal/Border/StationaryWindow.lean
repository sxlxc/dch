module
public import DCH.Unified.Merger.PhysMergerFinal.Border.ReverseStream
public import DCH.Unified.Merger.PhysMergerFinal.Finish.Second
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Border
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open TieBookWrapper (Heap Row Split Name volume)
open PerturbCmp PhysMergerStep Overlay Filter ColumnRay MergerBands TwoPhaseEngine
open scoped Classical
open Fusion Refine Start.Decode
open GuardWindowBridge Schedule
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
variable {S T : Finset Point} {H : Finset Shortcut} {τ : Params}
  {W : EdgeWindows S (discretize T H)}
  {p q : SiteEnd S T H} {s : PayloadState S} {j : Refine.Job S T H} {tab : CandidateTable S}
  {os out : List Op} {rs : List (Report S T H)} {bs : List (StoredBand S T H)}
  {es : List (PhaseEvent S T H)} {zs : List SiteData} {events : List Event}


open Start
open MergerCharges CertRefine
variable {x : Data} {sd : Bool} {h base : Heap} {loc : Point → Loc}
  {v t : State} {m B limit k : ℕ} {a b : Contact.Bank} {z : Forward.Aux} {r : Forward.Scratch}

variable {root : ℕ} {I J : Inputs} {K G : Finset Point} {name : Name}
  {side flip : Bool} {pt : Point} {xs : List Point} {old f : Heap} {src out : Start.Memory}
  {job : Work root I J K G name side flip pt xs old f src out}
open Launch (edited oldInner)

open Set
variable {u w lo hi : Loc} {g : Heap} {l d : BoundRec} {vs : List Loc}
  {handle : Word} {phi n : ℕ} {ys : List SiteData} {o : Forward.Memory}


open Historical Exchange
variable {V : Finset Point} {view : SpliceView} {left right : Point}
  {oldP oldQ : SiteEnd S V H} {ss : List SiteData}
local notation "Prior" => SiteEnd S V H


open GuardIndex ArchiveWindow
variable {oldA oldB : SiteEnd S V H} {all : Historical.Sites tab oldA oldB}
  {part : all.Local oldP oldQ}
  {R : Finset Shortcut} {oldTab : CandidateTable V}
  {prior : Opposite (K:=R) oldTab all.bands}
  {sites : Historical.Sites tab p q} {written : ℕ}
  {prefix_ middle suffix_ : List SiteData}


open Refinement (RunMem First)
open Finish Second
variable {target : RunMem} {elapsed : ℕ} {seed : CursorMem} {a₀ : Enclosed job seed}
  {first : First a₀ target elapsed τ}
  {s' y : State} {div : Heap} {initial final : Refine.Scratch} {work : ℕ} {credit : ℕ}

theorem relink {raw : List (SiteBand S T H)}
    (links : List.Forall₂ (Link τ) raw ss)
    (ch : List.Forall₂ Normal.Change ss ys) : List.Forall₂ (Link τ) raw ys := by
  induction links generalizing ys with
  | nil => cases ch;exact .nil
  | @cons b z _ _ h _ ih =>
    cases ch with
    | cons c t =>
      obtain ⟨_,_,_,rfl,_⟩ := c
      cases b with
      | ordinary b => cases b with
        | normal => exact .cons h (ih t)
        | inverted => contradiction
      | reversed => contradiction

theorem sta_window (d : Passage first s' y events div initial final work)
    (win : Second.Flanks first.pass.ctx.toSlab (Reverse.bands first) d.result.op credit) :
    ∃ pre post, History.plain job.x (!side) =
        pre ++ (stream false first.pass.ctx.rows ++ post) ∧
      List.Forall₂ (History.Corresponds τ) (Exchange.inside win.forward)
        (pre ++ d.result.sta ++ post) := by
  have al := first.pass.ctx.aligned
  have src := first.pass.ctx.source false
  have in_ : stream false first.pass.ctx.rows ⊆ History.plain job.x (!side) := by
    obtain ⟨a,b,h⟩ := src
    change History.plain job.x (!side) = _ at h
    intro z m
    rw [h]
    simp [m]
  obtain ⟨pre,post,h,before,after⟩ := left_split first.pass.ctx.w al in_
  have links := first_links first
  rw [← d.result.stationary] at links
  exact ⟨pre,post,h,ordinary_patch (guarded_retype first.pass.ctx.w) first.pass.ctx.fr win.patch
    win.bracket.1 win.bracket.2 before after
    (relink links d.result.normal.sta_change) win.closed⟩

end DCH.Unified.Merger.PhysMergerFinal.Border
