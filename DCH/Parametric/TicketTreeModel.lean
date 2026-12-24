module

public import DCH.Parametric.TicketTreeLookup
public import DCH.Incremental.WriteMachine
public import DCH.Perturb.Serial
import all Batteries.Recycling.RBTree.Basic
import all Batteries.Recycling.RBTree.Depth
import Mathlib.Tactic

/-! The physical tree represents the same map as TicketBook. Payloads
contain two coordinates, a field for the live handle and the perturbation exponent. -/
@[expose] public section
noncomputable section
namespace DCH.Parametric.Outer.Catalog.TicketTree
open PointerMachine Columns.TreeMachine Merger.Physical.BridgeCode Kinetic
open Cslib.Algorithms.Lean RBTree
open scoped Classical


abbrev Rows := FingerTree.ReadCode.Block.Heap 4

structure Directory where
  tree : Tree
  ids : Finset ℕ
  read : Word → Data
  owner : ℕ → Word

def payload (r : Data) (owner : Word) : Fin 4 → Word :=
  ![.scalar (ofLex r.1).1,.scalar (ofLex r.1).2,owner,.scalar (Perturb.serialExponent 3 r.2)]

def encode (r : Data) := payload r (.scalar r.2)

def Directory.row (d : Directory) (i : ℕ) := payload (d.read (.ptr i)) (d.owner i)

structure At (h : Rows) (d : Directory) (b : TicketBook) : Prop where
  index : pointProbe.Index (Prod.fst ∘ d.read) d.ids h d.tree
  model : contents d.read d.tree=b.index.1
  rows : ∀ i∈d.ids,h.lookup i=some (d.row i)
  count : d.ids.card=b.next

def empty : Directory := ⟨.nil,∅,fun _ => (toLex (0,0),0),fun _ => .nil⟩

theorem empty_at (h : Rows) : At h empty .empty := by
  exact ⟨⟨.nil,trivial,fun _ i => False.elim (Finset.notMem_empty _ i),trivial,
    Finset.disjoint_empty_right _⟩,rfl,fun _ i => False.elim (Finset.notMem_empty _ i),rfl⟩

variable {h : Rows} {d : Directory} {b : TicketBook}

theorem At.depth (at_ : At h d b) : d.tree.depth ≤ 2*logBudget b.next := by
  have size := b.index.2.depth_bound
  change b.index.1.depth≤2*(b.index.size+1).log2 at size
  rw [Nat.log2_eq_log_two,←at_.model,Incremental.WriteMachine.contents_depth] at size
  have lg := Nat.log_le_clog 2 (b.index.size+1)
  have more := Rebuild.logBudget_mono b.size
  unfold logBudget at *
  omega

theorem At.query_eq (at_ : At h d b) (k : Key) :
    query d.read k d.tree=b.index.findEntry? k := by
  unfold query
  rw [at_.model]
  rfl

theorem At.located (at_ : At h d b) {k : Key} {w : Word}
    (found : result d.ids d.read w (query d.read k d.tree)) :
    (w=.nil ∧ b.index.find? k=none) ∨
    (∃ i∈d.ids,∃ j,w=.ptr i ∧ b.index.find? k=some j ∧ d.read w=(k,j)) := by
  rw [at_.query_eq] at found
  cases eq : b.index.findEntry? k with
  | none =>
    rw [eq] at found
    exact .inl ⟨found,by simp [RBMap.find?,eq]⟩
  | some item =>
    obtain ⟨x,j⟩ := item
    have same : k=x := compare_eq_iff_eq.mp (RBMap.findEntry?_some_eq_eq eq)
    subst x
    rw [eq] at found
    obtain ⟨⟨i,mem,ptr⟩,read⟩ := found
    exact .inr ⟨i,mem,j,ptr,by simp [RBMap.find?,eq],read⟩

end DCH.Parametric.Outer.Catalog.TicketTree
