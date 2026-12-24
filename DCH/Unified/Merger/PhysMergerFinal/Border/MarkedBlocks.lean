module
public import DCH.Unified.Merger.PhysMergerFinal.Border.Margins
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

variable {hist : List (Bool × SiteData)} {own : SpliceView.AnchorOwners view}
  {w : History.Guarded τ S V T H R ss us view left right own}
local notation "oldRows" => storedRows (UpperChain V) rfl

theorem endpoints_distinct {m n : HeldSegment S R oldTab}
    (ord : ReverseJobs.OrderedBlocks was)
    (width : ∀ z ∈ was, z.a.point.1 < z.b.point.1)
    (mu : m ∈ was) (nu : n ∈ was) (h : m.a.point = n.a.point ∨ m.b.point = n.b.point) :
    m = n := by
  have off {x y : HeldSegment S R oldTab} (a : x.a.point.1 < x.b.point.1)
      (b : y.a.point.1 < y.b.point.1) (c : x.b.point.1 ≤ y.a.point.1)
      (key : x.a.point = y.a.point ∨ x.b.point = y.b.point) : False :=
    key.elim (fun k => (a.trans_le c).ne (congrArg Prod.fst k))
      (fun k => (c.trans_lt b).ne (congrArg Prod.fst k))
  induction was with
  | nil => contradiction
  | cons y ys ih =>
    have pair := List.pairwise_cons.mp ord
    have u := width m mu
    have v := width n nu
    rcases List.mem_cons.mp mu with e|a <;> rcases List.mem_cons.mp nu with f|b
    · exact e.trans f.symm
    · subst y;exact False.elim (off u v (pair.1 _ b) h)
    · subst y;exact False.elim (off v u (pair.1 _ a) (h.imp Eq.symm Eq.symm))
    exact ih pair.2 (fun z mz => width z (.tail _ mz)) a b

theorem block_unique (pair : History.Pair τ S V H R ss us)
    {m n : HeldSegment S R oldRows}
    (mu : m ∈ pair.back.blocks) (nu : n ∈ pair.back.blocks)
    (key : m.a.point = n.a.point ∨ m.b.point = n.b.point) : m = n := by
  refine endpoints_distinct (ReverseJobs.blocks_layout pair.archive pair.back).1 ?_ mu nu key
  intro z m
  obtain ⟨e,f,hit,l,r⟩ := coface pair.back m
  have span := (pair.archive.tiling.restrictions _ hit).2.2.1
  change e.point.1 < f.point.1 at span
  rwa [←l,←r] at span

namespace Margins
variable {s : Shell τ view w.faces.p.point w.faces.q.point w.pair.back.blocks whole core us}
    (a₀ : Margins w hist s)
include a₀

theorem left_block {m : HeldSegment S R oldRows}
    (open_ : inward view false w.faces.p.point = true) (mem : m ∈ w.pair.back.blocks)
    (key : m.b.point = w.faces.p.point) :
    List.Forall₂ (History.Corresponds τ) (stored m.cells) a₀.pre := by
  obtain ⟨x,hx,eq⟩ := s.first open_
  have hit := List.mem_of_mem_head? (show x ∈ s.live.head? from hx)
  have live : x ∈ w.pair.back.blocks := by rw [s.old_eq];simp [hit]
  obtain rfl := block_unique w.pair mem live (.inr (key.trans eq.symm))
  have one := a₀.first
  rw [open_] at one
  rw [a₀.shape] at hx
  obtain ⟨y,shape⟩ := List.length_eq_one_iff.mp one
  rw [shape,List.singleton_append,List.head?_cons] at hx
  obtain rfl := Option.some.inj hx
  have low := a₀.low
  rw [shape,TracedRows,Seeding.records,List.flatMap_singleton] at low
  exact low

theorem right_block {m : HeldSegment S R oldRows}
    (open_ : inward view true w.faces.q.point = true) (mem : m ∈ w.pair.back.blocks)
    (key : m.a.point = w.faces.q.point) :
    List.Forall₂ (History.Corresponds τ) (stored m.cells) a₀.post := by
  obtain ⟨x,hx,eq⟩ := s.last open_
  have hit := List.mem_of_mem_getLast? (show x ∈ s.live.getLast? from hx)
  have live : x ∈ w.pair.back.blocks := by rw [s.old_eq];simp [hit]
  obtain rfl := block_unique w.pair mem live (.inl (key.trans eq.symm))
  have one := a₀.last
  rw [open_] at one
  rw [a₀.shape] at hx
  obtain ⟨y,shape⟩ := List.length_eq_one_iff.mp one
  rw [shape,←List.append_assoc,List.getLast?_concat] at hx
  obtain rfl := Option.some.inj hx
  have high := a₀.high
  rw [shape,TracedRows,Seeding.records,List.flatMap_singleton] at high
  exact high

end Margins

end DCH.Unified.Merger.PhysMergerFinal.Border
