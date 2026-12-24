module
public import DCH.Unified.Merger.PhysMergerFinal.Border.Wings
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


variable {raw : List (SiteBand S T H)}
local notation "B" => SiteBand S T H

def Link (τ : Params) : B → SiteData → Prop
  | .ordinary (.normal a b), z => z.lo.matches τ false a ∧ z.hi.matches τ true b ∧
    z.inner.map (Loc.eval τ) = closedPart (UpperChain S) a.point.1 b.point.1
  | _, _ => False

theorem forward_link (cells : Historical.Sites tab p q)
    (paired : (cells.bands.filter isForward).Forall₂ (Link τ) ss) :
    List.Forall₂ (History.Corresponds τ) (Exchange.inside cells) ss := by
  induction cells generalizing ss with
  | done => cases paired;exact .nil
  | step cell _ ih =>
    cases cell with
    | forward =>
      simp only [Historical.Sites.bands,List.filter_cons,isForward] at paired
      cases paired with
      | cons hd rest => exact .cons ⟨hd.1,hd.2.1,hd.2.2⟩ (ih rest)
    | reverse => exact ih paired

theorem fused_link (raw : List B) :
    (SiteBand.fuse raw).filter isForward = raw.filter isForward := by
  induction raw with
  | nil => rfl
  | cons x xs ih =>
    change (SiteBand.put x.normalize (SiteBand.fuse xs)).filter _ = _
    cases x with
    | ordinary a =>
      cases a with
      | normal p q => exact congrArg (.ordinary (.normal p q) :: ·) ih
      | inverted => exact ih
    | reversed a d =>
      cases d with
      | equality => exact ih
      | cut j =>
        change (SiteBand.put (.reversed a (.cut j)) (SiteBand.fuse xs)).filter _ = xs.filter _
        rw [←ih]
        generalize SiteBand.fuse xs = bs
        cases bs with
        | nil => rfl
        | cons b _ =>
          cases b with
          | ordinary => rfl
          | reversed x _ => cases x <;> rfl

theorem margins_link (m : BandMargins S T H) :
    (m.close raw).filter isForward = raw.filter isForward := by
  rw [BandMargins.close,fused_link,List.filter_append,List.filter_append]
  have l : m.front.filter isForward = [] := by unfold BandMargins.front;split <;> rfl
  have r : m.back.filter isForward = [] := by unfold BandMargins.back;split <;> rfl
  rw [l,r,List.nil_append,List.append_nil]

theorem joined_lists {α β : Type*} {R : α → β → Prop} {as cs : List α} {bs ds : List β}
    (one : List.Forall₂ R as bs) (two : List.Forall₂ R cs ds) :
    List.Forall₂ R (as ++ cs) (bs ++ ds) := by
  induction one with
  | nil => exact two
  | cons h _ ih => exact .cons h ih

theorem ordinary_patch (a₀ : Retype S V T H view left right)
    (fr : FringeInput part prior view left right T) (w : ArchivePatch part sites written)
    (lo : w.old.low.point.1 < left.1) (hi : right.1 < w.old.high.point.1)
    (before : List.Forall₂ (History.Corresponds τ) (Exchange.inside part.before) prefix_)
    (after : List.Forall₂ (History.Corresponds τ) (Exchange.inside part.after) suffix_)
    (live : (raw.filter isForward).Forall₂ (Link τ) middle)
    (closed : ClosedFrom w.old raw w.window.live.bands) :
    List.Forall₂ (History.Corresponds τ) (Exchange.inside sites)
      (prefix_ ++ middle ++ suffix_) := by
  obtain ⟨l,r⟩ := wings a₀ fr w lo hi before after
  rw [local_append w.window,List.append_assoc]
  refine joined_lists l (joined_lists (forward_link w.window.live ?_) r)
  obtain ⟨m,eq,_⟩ := closed
  rw [eq,margins_link]
  exact live

end DCH.Unified.Merger.PhysMergerFinal.Border
