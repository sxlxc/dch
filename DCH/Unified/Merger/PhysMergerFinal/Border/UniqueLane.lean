module
public import DCH.Unified.Merger.PhysMergerFinal.Border.Stationary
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


theorem bound_unique (gp : GeneralPosition (S ∪ T : Finset Point)) (dis : Disjoint S T)
    (low : l.matches τ false p) (other : l.matches τ false q) : p = q := by
  apply SiteEnd.column_injective
  cases p <;> cases q
  case selected.selected => exact congrArg Prod.fst (low.2.1.symm.trans other.2.1)
  case selected.equality => exact Kind.noConfusion (low.1.symm.trans other.1)
  case equality.selected => exact Kind.noConfusion (low.1.symm.trans other.1)
  case equality.equality e f =>
    obtain ⟨_,one,a,ma,adj,hit⟩ := low
    obtain ⟨_,two,b,mb,adj',hit'⟩ := other
    obtain rfl := Option.some.inj ((show l.line = some a from ma).symm.trans mb)
    have right : e.r = f.r := one.symm.trans two
    have left : e.l = f.l := by
      apply upperVertex_x_injective e.edge.1 f.edge.1
      refine le_antisymm (le_of_not_gt fun gt => ?_) (le_of_not_gt fun gt => ?_)
      · exact e.edge.2.2.1.not_ge (right.symm ▸ f.edge.2.2.2 _ e.edge.1 gt)
      · exact f.edge.2.2.1.not_ge (right ▸ e.edge.2.2.2 _ f.edge.1 gt)
    have h := (SpineCore.Init.Compare.equality_x gp dis e adj hit).2
    rw [left,right] at h
    exact h.symm.trans (SpineCore.Init.Compare.equality_x gp dis f adj' hit').2

local notation "recS" => Exchange.Record tab T H
def Increasing (rs : List recS) :=
  rs.Pairwise fun r s => r.lo.point.1 < s.lo.point.1

theorem inside_order (cells : Historical.Sites tab p q) :
    Increasing (Exchange.inside cells) ∧
      ∀ r ∈ Exchange.inside cells, p.point.1 ≤ r.lo.point.1 := by
  induction cells with
  | done => exact ⟨.nil,by simp [Exchange.inside]⟩
  | @step a b c cell tail ih =>
    have width := cell.width
    cases cell with
    | forward =>
      refine ⟨.cons (fun r m => width.trans_le (ih.2 r m)) ih.1,?_⟩
      intro r mr
      rcases List.mem_cons.mp mr with rfl|m
      · exact le_rfl
      exact width.le.trans (ih.2 _ m)
    | reverse => exact ⟨ih.1,fun r m => width.le.trans (ih.2 _ m)⟩

theorem in_rows {α β : Type*} {R : α → β → Prop} {as : List α} {bs : List β}
    (rows : List.Forall₂ R as bs) (b : β) (m : b ∈ bs) : ∃ a ∈ as, R a b := by
  induction rows with
  | nil => contradiction
  | cons hd _ ih =>
    rcases List.mem_cons.mp m with rfl|m
    · exact ⟨_,List.mem_cons_self,hd⟩
    obtain ⟨a,ma,eq⟩ := ih m
    exact ⟨a,.tail _ ma,eq⟩

theorem located {rr : List recS} (g : GeneralPosition (S ∪ T : Finset Point)) (d : Disjoint S T)
    (pos : Increasing rr) (rows : List.Forall₂ (History.Corresponds τ) rr ss)
    (a : SiteEnd S T H) :
    ∀ u ∈ ss, ∀ v ∈ ss, u.lo.matches τ false a → v.lo.matches τ false a → u = v := by
  induction rows with
  | nil => simp
  | @cons b y bs ys hd more ih =>
    have lower := List.pairwise_cons.mp pos
    have off : ∀ z ∈ ys, z.lo.matches τ false a → b.lo.point.1 < a.point.1 := by
      intro z m good
      obtain ⟨c,mc,h⟩ := in_rows more z m
      exact (bound_unique g d h.low good) ▸ lower.1 c mc
    intro u mu v mv h k
    rcases List.mem_cons.mp mu with rfl|mu' <;> rcases List.mem_cons.mp mv with rfl|mv'
    · rfl
    · exact False.elim ((off v mv' k).ne (congrArg (fun p => p.point.1) (bound_unique g d hd.low h)))
    · exact False.elim ((off u mu' h).ne (congrArg (fun p => p.point.1) (bound_unique g d hd.low k)))
    exact ih lower.2 _ mu' _ mv' h k

end DCH.Unified.Merger.PhysMergerFinal.Border
