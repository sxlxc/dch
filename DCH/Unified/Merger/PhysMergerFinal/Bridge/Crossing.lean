module
public import DCH.Unified.Merger.PhysMergerFinal.Bridge.Backing
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Start.Bridge
open PointerMachine HeapFrame DCH.Merger
open DisjointCore DisjointCoreFront DisjointCoreWindow
open TieBookWrapper (Heap Row Name Split)
open PerturbCmp Filter MergerBands
open TaggedLane PointerBridgeSearch TaggedBridgeSearch
open DCH.Unified.JoinDelete (ifEq ifEq_true ifEq_false)

open CertRefine.Seed (Contains)
open FingerTree24Mut (Step)
open scoped Classical

variable {h : Heap} {i j : ℕ} {d : Bool} {τ : PerturbCmp.Params}
open Set
set_option maxHeartbeats 800000
set_option maxRecDepth 4096

open DisjointCoreBack LocalSearch
open MergerReplace.Search (model atAddr)
variable {A : Inputs} {g : Heap} {e : Point} {vs rest l r : List Loc}
  {F : Fence} {links : Links} {v : Loc} {y : Word}

open SymbolicBridgeSearch
open MergerReplace.Search (node)
open GuardWindowBridge Schedule
variable {S T : Finset Point} {L R : List Loc} {a c : Links} {Z : SymSep}

variable {x : Data} {pool : Finset Point} {item : Event} {u : Loc} {d' : Bool}

structure Crossing (x : Data) (g : Heap) (pool : Finset Point) (A : Inputs)
    (item : Event) (τ : PerturbCmp.Params) (d : Bool) (l r : List Loc) : Prop where
  pos : Position x item d l r
  divider : SymSepRow g item.query.sep item.query.z
  active : ∀ v ∈ item.query.z.points, v ∈ activePool pool
  shape : ∀ F : Fence, item.row 0 = .ptr F.l → item.row 1 = .ptr F.r → Seating item F
  denominator : item.query.z.denomNeZero τ
  inside : ∃ e ∈ A.equalities, item.query.z.evalX τ = e.1
  west : ∃ t, Order (x.lane d) τ (item.query.z.evalX τ) l t
  east : ∃ t, Order (x.lane (!d)) τ (item.query.z.evalX τ) t r

theorem Crossing.feasible (cross : Crossing x g pool A item τ d l r)
    (chain : ∀ d, ChainAt (x.lane d) τ (A.side d).toFinset) :
    Feasible (ask l r a c item.query.z item.query.sep) τ := by
  obtain ⟨_,_,m⟩ := cross.pos.left
  obtain ⟨_,_,n⟩ := cross.pos.right
  refine Bridge.feasible (piece (chain _) m.sub) (piece (chain _) n.sub) ?_ ?_
    cross.west.choose_spec.west cross.east.choose_spec.east cross.denominator
  · obtain ⟨_,_,rd⟩ := m
    intro eq;rw [eq] at rd;contradiction
  obtain ⟨_,_,rd⟩ := n
  intro eq;rw [eq] at rd;contradiction

theorem Crossing.west_safe (cross : Crossing x g pool A item τ d l r)
    (bk : Backing x h g pool item.query.sep) (safe : Protected x τ A) :
    Confined g l := by
  obtain ⟨e,me,key⟩ := cross.inside
  obtain ⟨_,_,left⟩ := cross.pos.left
  obtain ⟨t,eq,lo,hi⟩ := cross.west
  apply confined safe me (bk.rows _) bk.inc left.sub.subset
  intro v mv u mu off
  rw [eq] at mu
  have hit := hi u ((List.mem_append.mp mu).resolve_left off)
  rw [←key]
  exact ⟨min_lt_of_left_lt (lo v mv),lt_max_of_lt_right hit⟩

theorem Crossing.east_safe (cross : Crossing x g pool A item τ d l r)
    (bk : Backing x h g pool item.query.sep) (safe : Protected x τ A) :
    Confined g r := by
  obtain ⟨e,me,key⟩ := cross.inside
  obtain ⟨_,_,right⟩ := cross.pos.right
  obtain ⟨t,eq,lo,hi⟩ := cross.east
  apply confined safe me (bk.rows _) bk.inc right.sub.subset
  intro v mv u mu off
  rw [eq] at mu
  have hit := lo u ((List.mem_append.mp mu).resolve_right off)
  rw [←key]
  exact ⟨min_lt_of_right_lt hit,lt_max_of_lt_left (hi v mv)⟩

end DCH.Unified.Merger.PhysMergerFinal.Start.Bridge
