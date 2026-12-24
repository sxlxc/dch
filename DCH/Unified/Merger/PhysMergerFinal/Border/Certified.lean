module
public import DCH.Unified.Merger.PhysMergerFinal.Border.Domain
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


variable {G' : Finset Shortcut} {bands : List (SiteBand T S G')}
  {α β : ℝ} {m₀ : HeldSegment T H tab}


open Exchange Historical
variable {pieces : List (HeldSegment T H tab)} {sites : List SiteData}
  {cs : HeldSites tab p q}


theorem aligned_of (ok : List.Forall₂ (History.Corresponds τ) (stored cs) sites) :
    aligned τ cs sites := by
  induction cs generalizing sites with
  | done => cases ok; rfl
  | step cell more ih =>
    cases ok with
    | cons m tail =>
      refine ⟨m.low,m.high,m.points.trans ?_,ih tail⟩
      cases cell with
      | payload a => exact a.valid.1.points.symm
      | joined _ _ _ _ _ _ rows => exact rows.points.symm

theorem tile (cs : HeldSites tab p q)
    (model : RoofSite S T (discretize T H) H p.point.1 q.point.1) :
    SiteBand.Tiling (discretize T H) p.point.1 q.point.1 (cellBands cs) := by
  induction cs with
  | done => exact .nil _
  | @step p q r cell more ih =>
    exact .cons (.ordinary (.normal p q)) ⟨⟨cell.clear⟩,fun _ => (model.restrict le_rfl more.order).normal_polarity cell.clear⟩
      cell.order.1 (ih (model.restrict cell.order.1.le le_rfl))

theorem split_rows {α β : Type} {R : α → β → Prop} {l r : List α} {zs : List β}
    (m : List.Forall₂ R (l ++ r) zs) :
    ∃ s t, List.Forall₂ R l s ∧ List.Forall₂ R r t ∧ zs = s ++ t := by
  induction l generalizing zs with
  | nil => exact ⟨[],zs,.nil,m,rfl⟩
  | cons a l ih =>
    cases m with
    | cons one tail =>
      obtain ⟨s,t,first,last,rfl⟩ := ih tail
      exact ⟨_::s,t,.cons one first,last,rfl⟩

theorem gather_groups (match_ : List.Forall₂ (History.Corresponds τ) (Seeding.records pieces) sites)
    (sound : ∀ a ∈ pieces, RoofSite S T (discretize T H) H a.a.point.1 a.b.point.1) :
    ∃ groups : List (List SiteData), groups.flatten = sites ∧
      pieces.Forall₂ (fun z rows => aligned τ z.cells rows ∧
        SiteBand.Tiling (discretize T H) z.a.point.1 z.b.point.1 (cellBands z.cells)) groups := by
  induction pieces generalizing sites with
  | nil => cases match_;exact ⟨[],rfl,.nil⟩
  | cons a tail ih =>
    change List.Forall₂ _ (stored a.cells ++ Seeding.records tail) _ at match_
    obtain ⟨s,t,one,two,rfl⟩ := split_rows match_
    obtain ⟨g,rfl,more⟩ := ih two (fun z m => sound z (.tail _ m))
    exact ⟨s::g,rfl,.cons ⟨aligned_of one,tile a.cells (sound a List.mem_cons_self)⟩ more⟩

theorem outside_blocks (op : Opposite (K:=H) tab bands) :
    Seeding.records op.blocks = outside op := by
  induction op with
  | done => rfl
  | forward _ _ _ ih => exact ih
  | reverse _ _ _ _ _ _ _ _ ih => exact congrArg (_ ++ ·) ih

theorem certify {A B : List Point} (a : A = UpperChain A.toFinset)
    {pieces : List (HeldSegment B.toFinset H (storedRows A a))}
    (cols : pieces.map Seeding.columns = realBands A B)
    (match_ : List.Forall₂ (History.Corresponds τ) (Seeding.records pieces) sites)
    (sound : ∀ z ∈ pieces, RoofSite A.toFinset B.toFinset (discretize B.toFinset H) H
      z.a.point.1 z.b.point.1) : Certified τ A B H sites := by
  obtain ⟨groups,eq,ready⟩ := gather_groups match_ sound
  exact ⟨a,pieces,groups,cols,eq,ready⟩

end DCH.Unified.Merger.PhysMergerFinal.Border
