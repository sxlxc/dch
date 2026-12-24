module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.CodecQuartet
public import DCH.Unified.Merger.PhysMergerFinal.Bridge.Solve
import Mathlib.Tactic

/-! Both old and new interpretations of a bridge use the same transversal crossing. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Finish.Codec
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreCreate DisjointCoreWindow SpineCore
open TieBookWrapper (Heap Row Split Mem Code Micro Name)
open FingerTree24Mut (Step)
open PerturbCmp Filter
open scoped Classical
set_option maxRecDepth 4096
set_option maxHeartbeats 800000
variable {h g f : Heap} {root i j : ℕ} {d : Bool} {l r v : Loc} {vs : List Loc}
  {s : Mem} {c : Cut} {x : Data} {pre tail xs ys : List Loc} {row : Row}
  {I : Inputs} {K : Finset Point} {u : Name} {enc : Bool}

open DisjointCoreFront SpineFront CutList
variable {b flip : Bool} {a : Anchors} {J : Inputs} {G : Finset Point}
  {lo hi : Loc} {pkt : List Point} {y : Data} {τ : Params}

open ArchivePath TaggedLane
variable {start : State} {owner : TaggedPoint → Word}

open DCH.JoinDelete.Physical (Directory)
open SymbolicApply
variable {D : Directory}

open Extract
variable {p : Point} {k : ℕ}

variable {idx : IncidentRec} {base outer extra patch z : Heap} {tab : IncidentTable}
  {s t : Full} {e : Option Endpoints}

open Set Overlay
variable {S T : Finset Point} {o : OwnerRec} {z₀ : SiteData}

open DisjointCoreCreate.Bridge (Consecutive from_adjacent)
variable {A B : Inputs} {q : Point}

open Start.Bridge
open SymbolicBridgeSearch (SymSep SymSepRow)

/-- The four search nodes already store symbolic points. They can be used directly
as divider inputs even when the first or last node has an incoming jump. -/
def divider (o : OwnerRec) (l r : Loc) : SymSep :=
  .meet o.leftSrc.point l.point r.point o.rightSrc.point o.leftSrc.node l.node r.node o.rightSrc.node

structure AtDivider (A : Inputs) (τ : Params) (o : OwnerRec) (l r : Loc) : Prop where
  den : (divider o l r).denomNeZero τ
  cols : (divider o l r).evalX τ ∈ Ioo (o.leftSrc.eval τ).1 (l.eval τ).1 ∧
    (divider o l r).evalX τ ∈ Ioo (r.eval τ).1 (o.rightSrc.eval τ).1
  hit : ∃ q ∈ A.equalities, (divider o l r).evalX τ = q.1
  proper : edgeSlope (o.leftSrc.eval τ) (l.eval τ) < edgeSlope (r.eval τ) (o.rightSrc.eval τ)

theorem divider_hit (can : o.canonical τ A)
    (small : ∃ u v, Rim.Nested A.left.toFinset A.right.toFinset u v)
    (old : Quartet x o l r) (now : Quartet y o l r)
    (before : ∀ d, (x.lane d).map (Loc.eval τ) = UpperChain (A.side d).toFinset)
    (after : ∀ d, DisjointCoreFront.ChainAt (y.lane d) τ (B.side d).toFinset) :
    AtDivider B τ o l r := by
  obtain ⟨opp,ev⟩ := can
  rw [opp] at ev
  obtain ⟨u,v,n⟩ := small
  have proper : DisjointCoreCreate.Bridge.Proper (A.side o.left.side).toFinset
      (A.side (!o.left.side)).toFinset (o.left.eval τ) (o.right.eval τ)
      (o.leftSrc.eval τ) (o.rightSrc.eval τ) := by
    cases side : o.left.side
    · rw [side] at ev;exact DisjointCoreCreate.Bridge.west n ev
    rw [side] at ev;exact DisjointCoreCreate.Bridge.east n ev
  obtain ⟨a,b,q,left,right,west,east,xl,xr,rises,_⟩ := proper
  have prev := old.left.eval (before _)
  have next := old.right.eval (before _)
  have al : a = l.eval τ := upperVertex_x_injective left.2.1 prev.2.1
    ((left.2.2.2 _ prev.2.1 prev.2.2.1).antisymm (prev.2.2.2 _ left.2.1 left.2.2.1))
  have br : b = r.eval τ := upperVertex_x_injective right.1 next.1
    (le_antisymm (le_of_not_gt fun gt => right.2.2.1.not_ge (next.2.2.2 _ right.1 gt))
      (le_of_not_gt fun gt => next.2.2.1.not_ge (right.2.2.2 _ next.1 gt)))
  subst a b
  have a := now.left.eval (after _).order
  have b := now.right.eval (after _).order
  have div := MergerInit.meetFormula ⟨o.leftSrc.eval τ,l.eval τ⟩ ⟨r.eval τ,o.rightSrc.eval τ⟩ a.2.2.1 b.2.2.1 rises.ne
  have eq : (divider o l r).evalX τ = q.1 := by
    apply div.2.trans
    apply (div_eq_iff (sub_ne_zero.mpr rises.ne)).mpr
    dsimp only [Edge.intercept]
    unfold edgeHeight at xl xr
    linarith
  refine ⟨div.1,by rw [eq];exact ⟨west,east⟩,⟨q,?_,eq⟩,rises⟩
  obtain ⟨e,f,rfl,same,_⟩ := DisjointCoreCreate.Bridge.equalities a b west east xl xr
  rw [Inputs.equalities_sides _ o.left.side]
  exact ⟨e.front,same ▸ f.front⟩

theorem guarded_divider (lay : HistoricalLayout x root I K u h)
    (guard : Guard y g J G) (m : o ∈ DisjointCoreFront.owners x)
    (old : Quartet x o l r) (now : Quartet y o l r) :
    ∀ᶠ τ in levels, AtDivider (painted τ J G) τ o l r := by
  obtain ⟨z,mem,own⟩ := List.mem_filterMap.mp m
  filter_upwards [lay.logical.geometry,Seek.nested lay.logical.legal K,guard.2.2] with τ past n ok
  exact divider_hit (past.2.1.sources z mem o own) n old now
    (fun d => (past.2.1.directions d).source.trans (past.1.legal.side_canonical d)) ok.1

end DCH.Unified.Merger.PhysMergerFinal.Finish.Codec
