module
public import DCH.Unified.Merger.PhysMergerFinal.Border.ReverseStream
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

theorem unaffected {p q : Point} (wing : ReverseWing view V T left right dir)
    (edge : Adjacent (upperVertices V) p q)
    (off : away p.1 ∨ away q.1) :
    Adjacent (upperVertices T) p q := by
  cases dir with
  | false =>
    have lt : p.1 < left.1 := off.elim id (fun h => edge.2.2.1.trans h)
    obtain ⟨x,u,v⟩ := exists_between (lt_min lt edge.2.2.1)
    exact DCH.Merger.Physical.PaperReplace.EqualityIndex.outside_edge
      wing.edit wing.left wing.right edge ⟨u,(lt_min_iff.mp v).2⟩ (.inl (lt_min_iff.mp v).1)
  | true =>
    have lt : right.1 < q.1 := off.elim (fun h => lt_trans h edge.2.2.1) id
    obtain ⟨x,u,v⟩ := exists_between (max_lt lt edge.2.2.1)
    exact DCH.Merger.Physical.PaperReplace.EqualityIndex.outside_edge
      wing.edit wing.left wing.right edge ⟨(max_lt_iff.mp u).2,v⟩ (.inr (max_lt_iff.mp u).1)

theorem wing_bound {high : Bool} (wing : ReverseWing view V T left right dir)
    (off : away a.point.1) (key : i.point = a.point)
    (old : l.matches τ high a) : l.matches τ high i := by
  have same : i = wing.endpoint a off :=
    SiteEnd.column_injective (congrArg Prod.fst (key.trans (wing.same_end a off).point))
  rw [same]
  cases a with
  | equality => exact old
  | selected c =>
    obtain ⟨kind,eval,line,m,adj,origin,hit⟩ := old
    have unaffected' : away (line.a.eval τ).1 ∨ away (line.b.eval τ).1 := by
      cases high
      · right
        rw [show line.b.eval τ = c.origin from origin]
        exact off
      left
      rw [show line.a.eval τ = c.origin from origin]
      exact off
    change l.matches τ high (.selected (wing.selected c off))
    refine ⟨kind,eval,line,m,unaffected wing adj unaffected',origin,?_⟩
    rw [wing.left_exit c off,wing.right_exit c off]
    exact hit

theorem wing_cells (wing : ReverseWing view V T left right dir)
    (old : HeldSites oldTab a b) (new_ : HeldSites rows i j)
    (eq : tokens new_ = tokens old) (lo : away a.point.1) (hi : away b.point.1)
    (al : List.Forall₂ (History.Corresponds τ) (stored old) ss) :
    List.Forall₂ (History.Corresponds τ) (stored new_) ss := by
  induction old generalizing i j ss with
  | done =>
    cases new_ with
    | done => cases al;exact .nil
    | step => simp [tokens] at eq
  | @step x y z arc more ih =>
    cases new_ with
    | done => simp [tokens] at eq
    | @step _ v _ c tail =>
      cases al with
      | cons hd rest =>
        obtain ⟨pair,eq⟩ := List.cons.inj eq
        have p : i.point = x.point := (Prod.mk.inj pair).1
        have q : v.point = y.point := (Prod.mk.inj (Prod.mk.inj pair).2).1
        have mid := wing.within lo hi ⟨arc.order.1.le,more.order⟩
        refine .cons ⟨wing_bound wing lo p hd.low,wing_bound wing mid q hd.high,
          hd.points.trans ?_⟩ (ih tail eq mid hi rest)
        change closedPart (UpperChain V) x.point.1 y.point.1 =
          closedPart (UpperChain T) i.point.1 v.point.1
        rw [p,q,wing.closed_part _ _ lo.onWing mid.onWing]

end DCH.Unified.Merger.PhysMergerFinal.Border
