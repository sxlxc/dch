module
public import DCH.Unified.Merger.PhysMergerFinal.Border.RankedWings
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


open Historical.ReverseWing
variable {a b : SiteEnd V S R} {i j : SiteEnd T S R} {dir : Bool}
  {rows : CandidateTable T}
local notation "away" => ReverseWing.Before (l:=left) (r:=right) (d:=dir)
local notation "Ar" => HeldSegment S R oldTab
local notation "Br" => HeldSegment S R rows

open Seeding
variable {pre post mid was : List (HeldSegment S R oldTab)}
  {head tail core whole : List (HeldSegment S R rows)}
  {bands : List (SiteBand S T H)} {us : List SiteData}

def limits (z : HeldSegment S R rows) := (z.a.point,z.b.point)

theorem replace_blocks (op : Opposite (K:=R) rows bands)
    (eq : whole.map limits = op.blocks.map limits) :
    ∃ new_ : Opposite (K:=R) rows bands, new_.blocks = whole := by
  induction op generalizing whole with
  | done =>
    have h : whole = [] := List.map_eq_nil_iff.mp eq
    exact ⟨.done,h.symm⟩
  | forward p q _ ih =>
    obtain ⟨o,rfl⟩ := ih eq
    exact ⟨.forward p q o,rfl⟩
  | reverse e f a b one two _ _ ih =>
    cases whole with
    | nil => contradiction
    | cons z zs =>
      obtain ⟨hit,tail⟩ := List.cons.inj eq
      obtain ⟨o,rfl⟩ := ih tail
      exact ⟨.reverse e f z.a z.b ((Prod.mk.inj hit).1.trans one)
        ((Prod.mk.inj hit).2.trans two) z.cells o,rfl⟩

def TracedRows (τ : Params) (xs : List (HeldSegment S R rows)) (ss : List SiteData) :=
  List.Forall₂ (History.Corresponds τ) (Seeding.records xs) ss

theorem traced_append (l : TracedRows τ head ss) (r : TracedRows τ tail us) :
    TracedRows τ (head ++ tail) (ss ++ us) := by
  unfold TracedRows
  rw [Seeding.records,List.flatMap_append]
  exact joined_lists l r

theorem traced_split (l : TracedRows τ (head ++ tail) ss) :
    ∃ a b, TracedRows τ head a ∧ TracedRows τ tail b ∧ ss = a ++ b := by
  unfold TracedRows Seeding.records at *
  rw [List.flatMap_append] at l
  exact split_rows l

structure Recast (τ : Params) (core : List (HeldSegment S R rows))
    (xs : List (HeldSegment S R rows)) (ss : List SiteData) : Prop where
  ends : xs.map limits = core.map limits
  linked : TracedRows τ xs ss

theorem recast_core {x : Finset Point} {op : Opposite (K:=R) rows bands}
    {fresh : List (Bool × SiteData)} (woven : Second.Woven τ x op ss us fresh) :
    Recast τ op.blocks op.blocks us := by
  obtain ⟨shape,gs,rfl,groups⟩ := woven
  clear shape
  refine ⟨rfl,?_⟩
  generalize op.blocks = blocks at *
  induction groups with
  | nil => exact .nil
  | cons hd _ ih => exact History.append_rows hd.1 ih

end DCH.Unified.Merger.PhysMergerFinal.Border
