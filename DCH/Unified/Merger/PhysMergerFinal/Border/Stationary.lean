module
public import DCH.Unified.Merger.PhysMergerFinal.Border.Positions
public import DCH.Unified.Merger.PhysMergerFinal.Reverse.Shelf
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


variable {raw : List (SiteBand S T H)} {entries : List Reverse.Entry}

theorem reverse_lists {α β : Type*} {R : α → β → Prop} {as : List α} {bs : List β}
    (h : List.Forall₂ R as bs) :
    List.Forall₂ R as.reverse bs.reverse := by
  induction h with
  | nil => exact .nil
  | cons h _ ih =>
    rw [List.reverse_cons,List.reverse_cons]
    exact joined_lists ih (.cons h .nil)

theorem from_pins (fit : List.Forall₂ (Reverse.Fits τ) raw entries)
    (out : ∀ z ∈ entries.filterMap Reverse.Entry.stationary, CorrectLane τ S z) :
    (raw.filter isForward).Forall₂ (Link τ) (entries.filterMap Reverse.Entry.stationary) := by
  induction fit with
  | nil => exact .nil
  | cons pin _ ih =>
    cases pin with
    | normal plain =>
      exact .cons ⟨plain.2.1,plain.2.2,(out _ List.mem_cons_self).trans
        (closed_positions plain.2.1 plain.2.2).symm⟩ (ih (fun z m => out _ (.tail _ m)))
    | _ => exact ih out

open Refinement (RunMem First)
variable {target : RunMem} {elapsed : ℕ} {seed : CursorMem} {a₀ : Enclosed job seed}

theorem first_links (first : First a₀ target elapsed τ) :
    ((Reverse.bands first).filter isForward).Forall₂ (Link τ)
      (first.entries.filterMap Reverse.Entry.stationary).reverse := by
  have lane := correct_lane first.ordered.sweep.reports first.pass.aligned.prepared
    first.ordered.sweep.parked
  have link := reverse_lists (from_pins first.ordered.fit
    (fun z m => lane z (first.ordered.parked.mem_iff.mp m)))
  rw [←List.filter_reverse,List.reverse_reverse] at link
  exact link

end DCH.Unified.Merger.PhysMergerFinal.Border
