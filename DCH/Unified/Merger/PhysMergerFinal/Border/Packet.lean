module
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

theorem right_blocks (w : History.Guarded τ S V T H R ss us view left right own)
    (al : List.Forall₂ (HistoricalRow τ view R) w.faces.part.live.bands hist)
    (sub : stream true hist ⊆ us) :
    ∃ pre mid post, w.pair.back.blocks = pre ++ (mid ++ post) ∧
      pre.length = w.faces.part.before.spans ∧ post.length = w.faces.part.after.spans ∧
      TracedRows τ mid (stream true hist) := by
  obtain ⟨a,b,c,eq⟩ := old_blocks w.faces.part w.pair.back
  have old := w.pair.opposite
  rw [←outside_blocks,eq] at old
  obtain ⟨pre,tail,_,rest,shape⟩ := traced_split old
  obtain ⟨live,post,before,_,cut⟩ := traced_split rest
  have gp : GeneralPosition (V ∪ S : Finset Point) := by rw [Finset.union_comm];exact w.facts.oldGP
  have now := right_alignment b al
  rw [←outside_blocks b] at now
  have eq' := right_unique _ now before sub (by intro y my;rw [shape,cut];simp [my])
    (located gp w.facts.oldDis.symm (right_order _) w.pair.opposite)
  refine ⟨a.blocks,b.blocks,c.blocks,eq,(w.faces.part.before.spans_blocks _).symm,
    (w.faces.part.after.spans_blocks _).symm,?_⟩
  rw [eq']
  exact before

theorem strip_interior {α : Type*} {as bs cs ds es fs : List α} {i j : ℕ}
    (eq : as ++ (bs ++ cs) = ds ++ (es ++ fs)) (lo : ds.length = as.length+i)
    (hi : fs.length = j+cs.length) :
    ∃ l r, bs = l ++ (es ++ r) ∧ l.length = i ∧ r.length = j := by
  let l := ds.drop as.length
  let r := fs.take j
  have nl : l.length = i := by simp [l,lo]
  have nr : r.length = j := by simp [r,hi]
  have first : ds = ds.take as.length ++ l := (List.take_append_drop ..).symm
  have last : fs = r ++ fs.drop j := (List.take_append_drop ..).symm
  have zip : as ++ (bs ++ cs) = ds.take as.length ++ ((l ++ (es ++ r)) ++ fs.drop j) :=
    eq.trans (by simp only [List.append_assoc];rw [←List.append_assoc (ds.take as.length),←first,←last])
  exact ⟨l,r,(strip_lengths zip (by simp [lo]) (by simp [hi])).2.1,nl,nr⟩

theorem traced_unique {l r : List SiteData}
    (a : TracedRows τ mid l) (b : TracedRows τ mid r)
    (pair : History.Pair τ S V H R ss us) (sub : l ⊆ us) (incl : r ⊆ us) :
    l = r :=
  right_unique _ a b sub incl (located pair.strip.flip.gp pair.strip.flip.dis
    (right_order pair) pair.opposite)

end DCH.Unified.Merger.PhysMergerFinal.Border
