module

public import DCH.JoinDelete.ExtractorRouteSpec
import Mathlib.Tactic

/-! Reading published slots in the two namespaces used by the same books and native session. -/
@[expose] public section
noncomputable section
namespace DCH.JoinDelete.Physical.ExtractorGate
open PointerMachine FingerTree.Code Merger Merger.Physical SourceSplice ForkPath
open SharedHandle.Alignment (Item locate addresses)
open ExtractorMove (Mem)
open scoped Classical

variable {σ : Type} {op : Operations σ} {rep : σ → Inputs → LocatorTable → Prop}
  {φ : σ → ℕ} {C : ℕ} {I J : Inputs} {loc : LocatorTable} {p : Point} {d : Bool} {L : List Point}

namespace Routed
open ForkPath.Borrowed.Compact
open Merger.Physical.PaperReplace.Direct.Junction.Gaps
open Books (ResidentState)
open History
open Zig

local notation "cap_" => bound Books.rate
variable {s : Cache} {g : Point → ℕ} {π : Equiv.Perm ℕ}
  {a : CallResult ResidentState}

open ExtractorMove (Local)
variable {D : Physical.Directory} {h : Storage} {dir l r i : ℕ}
  {u t : Local} {w z : History.State} {b : Port.Store}
  {book : LocatorTable} {e : Request} {fields : Port.Table a.state}

/-- The permutation is a proof device only. The pipeline actually
reads reverse links on entry and writes forward links for fresh slots. -/
def matchesAt (w : History.State) (book : LocatorTable) (π : Equiv.Perm ℕ) :=
  ∀p∈w.input.visible, π (book.locate p)=w.loc p

def names (w : History.State) (book : LocatorTable) : Equiv.Perm ℕ :=
  if h : ∃π,matchesAt w book π then Classical.choose h else Equiv.refl _

def cache (w : History.State) (b : Port.Store) (book : LocatorTable) : Cache :=
  ⟨b.paper,w.input,names w book,0⟩

def named (w : History.State) (b : Port.Store) (book : LocatorTable) : LocatorTable :=
  ⟨w.loc,ops.read (cache w b book)⟩

structure Ready (D : Physical.Directory) (h : Storage) (dir l r : ℕ)
    (w : History.State) (b : Port.Store) (book : LocatorTable) : Prop where
  physical : w.Valid D h dir l r
  routing : Port.Good b w.input w.loc book

theorem Ready.agree (ok : Ready D h dir l r w b book) : matchesAt w book (names w book) := by
  have yes : ∃π,matchesAt w book π := Handle.align book
    (Books.spec.locators _ _ _ ok.routing.ready).1 (Paper.Stored_injective ok.physical.resident)
  unfold names
  split
  · exact Classical.choose_spec yes
  · contradiction

theorem Ready.represented (ok : Ready D h dir l r w b book) :
    layout (cache w b book) w.input (named w b book) :=
  ⟨rfl,rfl,book,ok.routing.ready,fun q hq => (ok.agree q hq).symm⟩

theorem Ready.read (ok : Ready D h dir l r w b book) (vis : p∈w.input.visible) :
    ops.read (cache w b book) (w.loc p)=some p :=
  (spec.locators _ _ _ ok.represented).2 p vis

theorem Ready.live (ok : Ready D h dir l r w b book) :
    ops.space (cache w b book)≤cap_*(1+w.input.left.length+w.input.right.length) :=
  spec.live _ _ _ ok.represented

def successorBook (w : History.State) (b : Port.Store) (book : LocatorTable)
    (e : Request) (a : CallResult ResidentState) :=
  Merger.Physical.PaperReplace.Direct.Symbolic.successor b.paper.base book w.input
    (e.next w.input) a.state.base

def reply (w z : History.State) (b : Port.Store) (book : LocatorTable)
    (e : Request) (a : CallResult ResidentState) :=
  edited (cache w b book) e.side e.point e.packet a (names z (successorBook w b book e a))

local notation "next_" => successorBook w b book e a
local notation "post_" => (Port.Store.mk a.state fields)
local notation "run_" => Port.Invoked D h dir l r w b book e a fields z u t i
local notation "answer_" => reply w z b book e a

theorem prior (call : run_) : Ready D h dir l r w b book :=
  ⟨call.old,call.prior⟩

theorem ready (call : run_) : Ready D h dir l r z post_ next_ :=
  ⟨call.valid,call.next⟩

theorem state_eq (call : run_) : (answer_).state=cache z post_ next_ := by
  change Handle.State.mk a.state (e.next w.input) (names z next_) 0=_
  rw [←call.update]
  rfl

end Routed

end DCH.JoinDelete.Physical.ExtractorGate
