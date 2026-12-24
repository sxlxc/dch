module

public import DCH.Parametric.TicketTreeDelete
import all Batteries.Recycling.RBTree.Depth
import Mathlib.Tactic

/-! Identify the machine result with the exact checked address used by
TaggedPhase.remove. Neither the check nor the cell is a caller hypothesis. -/
@[expose] public section
noncomputable section
namespace DCH.Parametric.Outer.Catalog.TicketTree
open PointerMachine Columns.TreeMachine Merger.Physical.BridgeCode Kinetic
open Cslib.Algorithms.Lean RBTree
open scoped Classical


open IntervalTree
variable {σ : Type} {ops : Merger.Operations σ} {rep : σ → Merger.Inputs → Merger.LocatorTable → Prop}
  {φ : σ → ℕ} {C : ℕ} {V : Type} {E : ℕ→ℕ} {hs : Merger.Spec ops rep φ C} {hp : VerticalHeap V E}
  {j : ℕ} {h frame : ArenaRows} {d : Directory} {p : Point}

variable {addr : Address → ℕ}

def target (a : Tagged hs hp j) (p : Point) (mem : p∈a.data.live) :=
  (checkedRun (a.data.hit p) (a.data.LiveHit p) (a.data.actual_hit p mem)).ret

theorem named (a : Tagged hs hp j) (p : Point) (mem : p∈a.data.live) :
    a.data.owners.find? (toLex p)=some (target a p mem).val.1 := by
  have read := checkedRun_eq (a.data.hit p) (a.data.LiveHit p) (a.data.actual_hit p mem)
  change ((LineMap.lookup a.data.owners p).ret.bind _)=some (target a p mem).val at read
  rw [(LineMap.lookup_ok ..).1] at read
  cases eq : a.data.owners.find? (toLex p) with
  | none => rw [eq] at read;contradiction
  | some i =>
    rw [eq,Option.bind_some] at read
    obtain ⟨c,_,pair⟩ := Option.map_eq_some_iff.mp read
    rw [←pair]

theorem before_erase (a : Tagged hs hp j) (p : Point) (mem : p∈a.data.live)
    (s : Full) (heap : s.heap=h ∪ frame) (dis : h.Disjoint frame)
    (local_ : Local h s d a.book) (one : Unique d a.book) (owners : Matches d a.data.owners addr)
    (x : s.reg 6=.scalar p.1) (y : s.reg 13=.scalar p.2) :
    ∃ t,owner.Runs s t (issueRate*(j+1)) s.size ∧ t.heap=s.heap ∧
      Local h t d a.book ∧ t.reg 18=.ptr (addr (target a p mem).val.1) ∧
      ∃i∈d.ids,d.coord i=p ∧ t.reg 5=.ptr i := by
  obtain ⟨t,go,same,rep,answer⟩ := owner_runs s heap dis local_ x y one owners (named a p mem)
  have bound := price local_.model (a.allocated.trans a.data.frame.epoch.capacity)
  refine ⟨t,go.mono ?_ le_rfl,same,rep,answer⟩
  unfold cost at bound
  unfold issueRate
  nlinarith only [bound,Nat.zero_le j,Nat.zero_le (toll d),Nat.zero_le (fee d.tree.depth)]

end DCH.Parametric.Outer.Catalog.TicketTree
