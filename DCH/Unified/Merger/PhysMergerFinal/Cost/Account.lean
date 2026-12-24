module
public import DCH.Unified.Merger.PhysMergerFinal.Cost.Window
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Cost
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreBack DisjointCoreFront
open TieBookWrapper (Heap Row Mem Split)
open MergerBands GuardWindow GuardWindowBridge Schedule Queue
open FingerTree24Mut (Step)
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 4096

open DisjointCoreWindow SpineCore SpineFront PerturbCmp Filter
open TieBookWrapper (Name)
open TaggedLane PointerBridgeSearch TaggedBridgeSearch
open Start.Bridge (side hull_of_side union_sides)
open Set

variable {x y : Data} {h g base : Heap} {root : ℕ} {I J A B : Inputs} {K G : Finset Point}
  {u : Name} {w : Words} {a : Anchors} {lo hi v : Loc} {b flip d dir : Bool}
  {pkt : List Point} {vs : List Loc} {p : Point} {o : OwnerRec} {τ : Params} {j : Fin 6}

open DCH.Merger.Physical.BridgeCode BypassTable Overlay CutList
variable {e : Point × Point} {view : SpliceView}


variable {fresh : List Point}

def ChargedEdge (x : Data) (lo v hi : Loc) (τ : Params) (e : Point × Point) :=
  ∀ o ∈ DisjointCoreFront.owners x, o.edge τ = e → o ∈ damageOwners x lo v hi

namespace Window
variable (W : Window x root base I A B τ a lo hi b view fresh)
local notation "P" => a.pivot.eval τ
local notation "L" => lo.eval τ
local notation "R" => hi.eval τ
local notation "M" => bank x lo a.pivot hi τ
local notation "D" => damageOwners x lo a.pivot hi

include W

theorem incident (m : o ∈ DisjointCoreFront.owners x) {dir}
    (eq : (o.dst dir).eval τ = P) : o ∈ D := by
  have mp := W.tst.lane (by simp : a.pivot ∈ [lo,a.pivot,hi])
  have md := (on_lane W.graph W.pad W.cert m dir).2
  have same := List.inj_on_of_nodup_map (eval_simple W.pad W.cert) (inAll md) (inAll mp) eq
  apply Finset.mem_union_left
  have one : o ∈ byContact x a.pivot dir := Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr m,same⟩
  cases dir
  · exact Finset.mem_union_left _ one
  exact Finset.mem_union_right _ one

theorem owner {l r : Point} (adj : Adjacent (upperVertices A.points) l r)
    (mix : Mixed (side A d) (side A (!d)) l r) :
    ∃ o ∈ DisjointCoreFront.owners x, o.edge τ = (l,r) := by
  have miss : l ∉ A.side (chooseSide A r) := by
    cases d <;> rcases mix with ⟨_,out,m,ne⟩|⟨_,out,m,ne⟩ <;>
      simp only [side,Inputs.side,Bool.not_true,Bool.not_false,Bool.false_eq_true,ite_true,ite_false,
        List.mem_toFinset] at out m ne <;>
      simp [DCH.Merger.chooseSide,m,ne,Inputs.side,out]
  exact List.mem_map.mp (W.cert.bridges.mem_iff.mpr ((initialBridges_correct A W.pad.legal l r).mpr ⟨adj,miss⟩))

theorem account (paid : ChargedEdge x lo a.pivot hi τ e) :
    Account A B b P M (corners x lo a.pivot hi τ) e := by
  refine ⟨Finset.subset_union_right,fun g _ mem => W.model mem,W.separated,?_⟩
  rintro g q own ⟨out,l,r,adj,span,mix,why⟩
  obtain ⟨o,m,eq⟩ := W.owner (d:=g) adj mix
  have bad : o ∈ D := by
    rcases why with a | b | s
    · exact W.incident (dir:=false) m ((congrArg Prod.fst eq).trans a)
    · exact W.incident (dir:=true) m ((congrArg Prod.snd eq).trans b)
    exact paid o m (eq.trans s)
  obtain ⟨dir,sd⟩ : ∃ dir, (o.dst dir).side = g := ⟨_,(selected W.cert m).mpr rfl⟩
  subst g
  have good := arm_good W.graph W.pad.legal W.cert m dir
  have gp : GeneralPosition (side A (o.dst dir).side ∪ side A (!(o.dst dir).side) : Finset Point) :=
    by rw [union_sides _ rfl]; exact W.pad.general
  have sp : q.1 ∈ Ioo (arm τ o dir).edge.1.1 (arm τ o dir).edge.2.1 := by
    change q.1 ∈ Ioo (o.edge τ).1.1 (o.edge τ).2.1
    rw [eq];exact span
  rcases good.cover (W.live _) gp own out sp (fun eq => W.ends m eq) with first|second|⟨act,loc⟩
  · exact .inl (Finset.mem_union_left _ (by simp [first]))
  · exact .inl (Finset.mem_union_left _ (by simp [second]))
  have key : (arm τ o dir).pair P L R ∈ savedPairs (M (o.dst dir).side) :=
    W.pairs.mpr ⟨o,bad,dir,rfl,act,rfl⟩
  have both : (arm τ o dir).pair P L R ∈ savedPairs (M true) ∪ savedPairs (M false) := by
    cases h : (o.dst dir).side
    · rw [h] at key; exact Finset.mem_union_right _ key
    rw [h] at key; exact Finset.mem_union_left _ key
  rcases loc with first|second|strict
  · exact .inl (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨_,both,Finset.mem_insert.mpr (.inl first)⟩))
  · exact .inl (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨_,both,Finset.mem_insert.mpr (.inr (Finset.mem_singleton.mpr second))⟩))
  exact .inr ⟨_,key,strict⟩

end Window

end DCH.Unified.Merger.PhysMergerFinal.Cost
