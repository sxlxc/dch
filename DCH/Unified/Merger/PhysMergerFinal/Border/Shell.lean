module
public import DCH.Unified.Merger.PhysMergerFinal.Border.Recast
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

structure Shell (τ : Params) (view : SpliceView) (p q : Point) (before : List (HeldSegment S R oldTab))
    (whole core : List (HeldSegment S R rows)) (old : List SiteData) where
  west : List (HeldSegment S R oldTab)
  live : List (HeldSegment S R oldTab)
  east : List (HeldSegment S R oldTab)
  old_eq : before = west ++ (live ++ east)
  first : inward view false p = true → ∃ m, live.head? = some m ∧ m.b.point = p
  last : inward view true q = true → ∃ m, live.getLast? = some m ∧ m.a.point = q
  prefix_ : List SiteData
  packet : List SiteData
  suffix_ : List SiteData
  source : old = prefix_ ++ (packet ++ suffix_)
  boundary : TracedRows τ live packet
  pre : List (HeldSegment S R rows)
  post : List (HeldSegment S R rows)
  result : whole = pre ++ (core ++ post)
  low : TracedRows τ pre prefix_
  high : TracedRows τ post suffix_
  beforeLow : TracedRows τ west prefix_
  beforeHigh : TracedRows τ east suffix_
  lowCodes : pre.map HeldSegment.code = west.map HeldSegment.code
  highCodes : post.map HeldSegment.code = east.map HeldSegment.code

def Shell.position {p q : Point} (s : Shell τ view p q was whole core us) (i j : ℕ) :=
  i = s.west.length + (inward view false p).toNat ∧
  j = (inward view true q).toNat + s.east.length

theorem shell (fr : FringeInput part prior view left right T)
    (w : Expanded part) (low : w.low.point.1 < left.1) (high : right.1 < w.high.point.1)
    (reached : w.Reached left right)
    (ranked : Ranked view oldP.point oldQ.point prior.blocks core whole
      part.before.spans part.after.spans)
    (old : List.Forall₂ (History.Corresponds τ) (outside prior) us) :
    ∃ s : Shell τ view oldP.point oldQ.point prior.blocks whole core us,
      s.position part.before.spans part.after.spans := by
  obtain ⟨l,r,⟨mid,cut,first,last⟩,⟨a,b,out,u,v⟩,i,j⟩ := ranked
  obtain ⟨lo,hi⟩ := far_detached fr w low high reached cut i j
  rw [←outside_blocks,cut] at old
  obtain ⟨pre,rest,prefix_,after,rfl⟩ := traced_split old
  obtain ⟨packet,post,live,suffix_,rfl⟩ := traced_split after
  exact ⟨⟨l,mid,r,cut,first,last,pre,packet,post,rfl,live,a,b,out,
    wing_records ⟨fr.edit,fr.left,fr.right⟩ lo u prefix_,
    wing_records ⟨fr.edit,fr.left,fr.right⟩ hi v suffix_,prefix_,suffix_,u,v⟩,i,j⟩

theorem Shell.plug {p q : Point} {op : Opposite (K:=R) rows bands}
    (s : Shell τ view p q was op.blocks core us) (new_ : Recast τ core whole ss) :
    ∃ o : Opposite (K:=R) rows bands, o.blocks = s.pre ++ (whole ++ s.post) ∧
      List.Forall₂ (History.Corresponds τ) (outside o) (s.prefix_ ++ ss ++ s.suffix_) := by
  obtain ⟨o,eq⟩ := replace_blocks (whole:=s.pre ++ (whole ++ s.post)) op
    (by refine Eq.trans ?_ (congrArg (List.map limits) s.result.symm);simp only [List.map_append,new_.ends])
  refine ⟨o,eq,?_⟩
  rw [←outside_blocks,eq,List.append_assoc]
  exact traced_append s.low (traced_append new_.linked s.high)

end DCH.Unified.Merger.PhysMergerFinal.Border
