module
public import DCH.Unified.Merger.PhysMergerFinal.Border.Margins
public import DCH.Merger.CreateRetainArchive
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

variable {N L : Finset Shortcut} {E : Finset Point}
  {e f : EdgeEquality S T H} {u v : EdgeEquality T S R}

theorem cut_bound {east : Bool} (keep : Historical.Preserves S T H N E)
    (mp : p.marks ⊆ E) (rec_ : l.matches τ east p) : l.matches τ east (keep.site p mp) := by
  cases p <;> exact rec_

theorem cut_forward (keep : Historical.Preserves S T H N E)
    (s : Historical.Sites tab p q) (marks : s.markerSet ⊆ E)
    (ord : List.Forall₂ (History.Corresponds τ) (Exchange.inside s) ss) :
    List.Forall₂ (History.Corresponds τ) (Exchange.inside (keep.sites s marks)) ss := by
  induction s generalizing ss with
  | done => cases ord; exact .nil
  | @step a b c cell rest ih =>
    have more := Historical.Preserves.more marks
    cases cell with
    | forward =>
      cases ord with
      | cons hd tail =>
        refine .cons ⟨cut_bound keep _ hd.low,cut_bound keep _ hd.high,hd.points.trans ?_⟩
          (ih _ tail)
        simp only [Historical.Preserves.point]
    | reverse => exact ih more ord

theorem rotated (pair : History.Pair τ S T H R ss us) :
    ∃ next : History.Pair τ T S R H us ss, next.archive.certs = pair.back.selections ∧
      next.back.selections = pair.archive.certs := by
  obtain ⟨t,o,swap⟩ := Exchange.turn pair.strip.toGeometry pair.archive pair.back
    pair.strip.lo pair.strip.hi
  have fw := History.active_rows pair.opposite
  rw [← swap.forward] at fw
  refine ⟨⟨pair.i,pair.j,pair.e,pair.f,pair.strip.flip,?_,?_,t,o,fw,
    by rw [swap.reverse];exact pair.ordinary⟩,swap.selections⟩
  · rw [pair.strip.lo,pair.strip.hi]
    exact pair.reverseRange
  rw [pair.strip.lo,pair.strip.hi]
  exact pair.range

theorem renewed (pair : History.Pair τ S T H R ss us)
    (keep : Historical.Preserves S T H N E) (marks : pair.archive.markerSet ⊆ E) :
    Nonempty (History.Pair τ S T N R ss us) := by
  obtain ⟨back,eq,_⟩ := keep.opposite pair.archive marks pair.back
  have bw := pair.opposite
  rw [←outside_blocks,←eq,outside_blocks] at bw
  exact ⟨⟨keep.equality pair.e,keep.equality pair.f,pair.i,pair.j,
    ⟨⟨pair.strip.gp,pair.strip.dis,keep.cuts,pair.strip.back⟩,pair.strip.lo,pair.strip.hi,
      pair.strip.width⟩,
    fun z => pair.range (keep.original z),pair.reverseRange,
    keep.sites pair.archive marks,back,cut_forward keep _ _ pair.ordinary,bw⟩⟩

end DCH.Unified.Merger.PhysMergerFinal.Border
