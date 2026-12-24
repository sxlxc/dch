module
public import DCH.Unified.Merger.PhysMergerFinal.Bridge.Seat
public import DCH.Unified.Merger.PhysMergerFinal.Bridge.Unique
public import DCH.Unified.Merger.PhysMergerFinal.Bridge.Clip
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

structure Backing (x : Data) (h g : Heap) (pool : Finset Point) (i : ℕ) : Prop where
  inc : Contains h g
  rows : ∀ d, Tagged h (x.lane d) (x.jump d)
  marks : ∀ d, ∀ v ∈ x.lane d, ∃ row, h.lookup v.addr = some row ∧ row 4 = TieBookWrapper.bit d
  points : ∀ d, InPool (x.lane d) pool
  free : i ∉ h

theorem node_live (tag : Tagged h vs links) (m : v ∈ vs) :
    ∃ row, h.lookup v.node = some row ∧ row 7 = .ptr v.addr := by
  obtain ⟨l,r,rfl⟩ := List.append_of_mem m
  obtain ⟨_,_,_,_,rd⟩ := read tag rfl
  exact ⟨_,rd,rfl⟩

theorem Backing.apart (bk : Backing x h g pool i)
    (a : v ∈ x.lane d) (b : u ∈ x.lane d') (eq : v.node = u.node) : d = d' := by
  obtain ⟨r,p,q⟩ := node_live (bk.rows d) a
  obtain ⟨s,l,t⟩ := node_live (bk.rows d') b
  rw [eq] at p
  cases Option.some.inj (p.symm.trans l)
  have same := Word.ptr.inj (q.symm.trans t)
  obtain ⟨r,rd,m⟩ := bk.marks _ v a
  obtain ⟨s,rd',m'⟩ := bk.marks _ u b
  rw [same] at rd
  cases Option.some.inj (rd.symm.trans rd')
  have bit := m.symm.trans m'
  cases d <;> cases d' <;> first | rfl | simp [TieBookWrapper.bit] at bit

theorem Backing.off (bk : Backing x h g pool i) (a : v ∈ x.lane d) : i ≠ v.node := by
  obtain ⟨_,rd,_⟩ := node_live (bk.rows d) a
  exact fun eq => bk.free (eq ▸ Finmap.mem_of_lookup_eq_some rd)

structure Position (x : Data) (item : Event) (d : Bool) (l r : List Loc) : Prop where
  left : ∃ i, item.row 0 = .ptr i ∧ Left (x.lane d) l i
  right : ∃ j, item.row 1 = .ptr j ∧ Right (x.lane (!d)) r j

theorem Position.unique (bk : Backing x h g pool i) (a : Position x item d l r)
    (b : Position x item d' L R) : d = d' ∧ l = L ∧ r = R := by
  obtain ⟨⟨j,hj,m⟩,k,hk,n⟩ := a
  obtain ⟨⟨j',hj',m'⟩,k',hk',n'⟩ := b
  cases Word.ptr.inj (hj.symm.trans hj')
  cases Word.ptr.inj (hk.symm.trans hk')
  obtain ⟨v,mv,eq⟩ := m.mem
  obtain ⟨u,mu,eq'⟩ := m'.mem
  cases bk.apart mv mu (eq.trans eq'.symm)
  exact ⟨rfl,Left.unique (bk.rows _).nd m m',Right.unique (bk.rows _).nd n n'⟩

end DCH.Unified.Merger.PhysMergerFinal.Start.Bridge
