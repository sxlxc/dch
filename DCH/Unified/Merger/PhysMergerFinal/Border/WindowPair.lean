module
public import DCH.Unified.Merger.PhysMergerFinal.Border.StationaryWindow
public import DCH.Unified.Merger.PhysMergerFinal.Border.Shell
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

open GuardIndex
variable {read : GuardAccess}

abbrev Outer (d : Passage first s' y events div initial final work)
    (m : Second.Margin first.pass.ctx.toSlab (Reverse.bands first) d.result.op read) :=
  Shell τ first.pass.ctx.view first.pass.ctx.w.faces.p.point first.pass.ctx.w.faces.q.point
    first.pass.ctx.w.pair.back.blocks m.window.reverse.blocks m.middle (History.plain job.x side)

theorem outer (d : Passage first s' y events div initial final work)
    (m : Second.Margin first.pass.ctx.toSlab (Reverse.bands first) d.result.op read) :
    ∃ h : Outer d m, h.position first.pass.ctx.w.faces.part.before.spans
      first.pass.ctx.w.faces.part.after.spans :=
  shell first.pass.ctx.fr m.window.patch.old m.window.bracket.1 m.window.bracket.2
    m.window.reached m.ranks first.pass.ctx.w.pair.opposite

theorem install_pair (d : Passage first s' y events div initial final work)
    (m : Second.Margin first.pass.ctx.toSlab (Reverse.bands first) d.result.op read)
    (h : Outer d m) {fresh : List (Reverse.Block job τ (Reverse.table job τ))}
    (areas : Recast τ m.middle fresh ss) :
    ∃ pre post, History.plain job.x (!side) =
        pre ++ (stream false first.pass.ctx.rows ++ post) ∧
      Nonempty (History.Pair τ (oldInner job τ) (edited job τ) (job.x.family τ side)
        (job.x.family τ (!side)) (pre ++ d.result.sta ++ post) (h.prefix_ ++ ss ++ h.suffix_)) := by
  obtain ⟨pre,post,old,ordinary⟩ := sta_window d m.window
  obtain ⟨o,_,opposite⟩ := Shell.plug (op:=m.window.reverse) h areas
  exact ⟨pre,post,old,of_braced (braced m.window) _ o ordinary opposite⟩

theorem install_closed (d : Passage first s' y events div initial final work)
    (m : Second.Margin first.pass.ctx.toSlab (Reverse.bands first) d.result.op read)
    (h : Outer d m) (same : m.middle = d.result.op.blocks) :
    ∃ pre post, History.plain job.x (!side) =
        pre ++ (stream false first.pass.ctx.rows ++ post) ∧
      Nonempty (History.Pair τ (oldInner job τ) (edited job τ) (job.x.family τ side)
        (job.x.family τ (!side)) (pre ++ d.result.sta ++ post)
        (h.prefix_ ++ d.result.edit ++ h.suffix_)) := by
  apply install_pair d m h (fresh:=d.result.op.blocks)
  rw [same]
  exact recast_core d.result.weave

end DCH.Unified.Merger.PhysMergerFinal.Border
