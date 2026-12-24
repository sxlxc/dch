module
public import DCH.Unified.Merger.PhysMergerFinal.Border.Braced
public import DCH.Merger.Machine.LostEqualityStableEdge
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


structure Retype (S V T : Finset Point) (H : Finset Shortcut) (view : SpliceView)
    (left right : Point) : Prop where
  edit : view.Valid V T
  low : view.leftEnd = some left
  high : view.rightEnd = some right
  shrink : upperClosure T ⊆ upperClosure V
  miss : ∀ e : EdgeEquality S V H, ∀ z ∈ upperVertices V, z.1 ≠ e.point.1

theorem same_point (key : ownerKey p = ownerKey oldP) : p.point = oldP.point := by
  cases p <;> cases oldP <;> simp only [ownerKey,Sum.inl.injEq,Sum.inr.injEq,
    reduceCtorEq] at key <;> exact key

namespace Retype
variable (a₀ : Retype S V T H view left right)
include a₀

theorem transfer {east : Bool} (key : ownerKey p = ownerKey oldP)
    (stable : StableEnd view oldP) (outside : oldP.point.1 < left.1 ∨ right.1 < oldP.point.1)
    (bound : l.matches τ east oldP) : l.matches τ east p := by
  have eq : p = retype a₀.edit a₀.shrink oldP stable :=
    SiteEnd.column_injective (congrArg Prod.fst ((same_point key).trans (retype_point a₀.edit a₀.shrink oldP stable).symm))
  rw [eq]
  cases oldP with
  | selected c => exact bound
  | equality e =>
    obtain ⟨knd,vertex,line,m,adj,hit⟩ := bound
    have span := DCH.Merger.Exterior.segment_column adj.2.2.1.le hit
    exact ⟨knd,vertex,line,m,
      DCH.Merger.Physical.PaperReplace.EqualityIndex.outside_edge a₀.edit a₀.low a₀.high adj
        (x:=e.point.1) ⟨lt_of_le_of_ne span.1 (a₀.miss e _ adj.1),
          lt_of_le_of_ne span.2 (a₀.miss e _ adj.2.1).symm⟩ outside,hit⟩

theorem preserve (old : Historical.Sites tab oldP oldQ) (now : Historical.Sites tab p q)
    (key : ownerKey p = ownerKey oldP) (keys : now.rowKeys = old.rowKeys)
    (stable : ∀ z ∈ oldP :: old.records, StableEnd view z)
    (far : ∀ z ∈ oldP :: old.records, z.point.1 < left.1 ∨ right.1 < z.point.1)
    (before : List.Forall₂ (History.Corresponds τ) (Exchange.inside old) ss) :
    List.Forall₂ (History.Corresponds τ) (Exchange.inside now) ss := by
  induction old generalizing p q ss with
  | done =>
    cases now with
    | done => cases before; exact .nil
    | step => simp [Historical.Sites.rowKeys] at keys
  | @step j₁ j₂ j₃ cell rest ih =>
    cases now with
    | done => simp [Historical.Sites.rowKeys] at keys
    | @step _ mid _ hd tail =>
      simp only [Historical.Sites.rowKeys,List.cons.injEq,Prod.mk.injEq] at keys
      obtain ⟨⟨next,eq⟩,ks⟩ := keys
      have more {ss : List SiteData} := ih (ss:=ss) tail next ks
        (fun z hz => stable z (List.mem_cons_of_mem _ hz))
        (fun z hz => far z (List.mem_cons_of_mem _ hz))
      cases cell <;> cases hd <;> simp only [Cell.crossingKeys,reduceCtorEq] at eq
      · cases before with
        | cons data later =>
          refine .cons ⟨a₀.transfer key (stable _ List.mem_cons_self) (far _ List.mem_cons_self) data.low,
            a₀.transfer next (stable _ (List.mem_cons_of_mem _ List.mem_cons_self)) (far _ (List.mem_cons_of_mem _ List.mem_cons_self)) data.high,?_⟩
            (more later)
          simpa only [same_point key,same_point next] using data.points
      · exact more before

end Retype

end DCH.Unified.Merger.PhysMergerFinal.Border
