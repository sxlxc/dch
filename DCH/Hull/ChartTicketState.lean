module

public import DCH.Hull.ChartTicketLaunch
public import DCH.Hull.ChartEpochDirectory
import Mathlib.Tactic

/-! The dictionary and the roster form one persistent part of a chart.
The additional private registers remain available to the primary structure. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Registry
open PointerMachine HeapFrame Parametric Kinetic Outer.Catalog
open Merger.Physical.BridgeCode (Script Atom ops)
open scoped Classical

variable {σ : Type} {opsM : Merger.Operations σ}
  {rep : σ → Merger.Inputs → Merger.LocatorTable → Prop} {φ : σ → ℕ} {C : ℕ}
  {hs : Merger.Spec opsM rep φ C} {V : Type} {D : ℕ → ℕ} {hp : VerticalHeap V D}
  {j K : ℕ} {a : Tagged hs hp j} {v : Roster.Image a} {h k frame : Rows 6}
  {d e : TicketTree.Directory} {p : Point} {addr : Address → ℕ}

def rate := 130+54*TicketTree.factor

namespace Wiring
variable (W : Wiring K)

def saved (m : PointerMachine.Store K 6) : TicketTree.Full :=
  TicketTree.core (RegisterMap.gather W.bank m)

structure Entry (a : Tagged hs hp j) (v : Roster.Image a) (addr : Address → ℕ)
    (d : TicketTree.Directory) (b : TicketBook) (m : PointerMachine.Store K 6) (scope : Option (Finset ℕ) := none) : Prop where
  mounted : Roster.Mounted W.header m v scope
  indexed : Roster.Indexed v addr m.heap d b
  book : TicketTree.Local m.heap (W.saved m) d b

def Rep (a : Tagged hs hp j) (m : PointerMachine.Store K 6) (scope : Option (Finset ℕ) := none) : Prop :=
  ∃ v addr d, W.Entry a v addr d a.book m scope

theorem Rep.stored {W : Wiring K} {m} (ok : W.Rep a m) :
    W.header.Stored j a.data.scan.ret m := by
  obtain ⟨v,_,_,r⟩ := ok
  exact r.mounted.stored

def Preserved (s t : Memory K 6) :=
  ∀i,W.Outside i → i≠W.header.live → i≠W.header.points → i≠W.header.arena → t.extra i=s.extra i

def issue : Routine (9+K) 6 :=
  .seq (port 0) (W.launch TicketTree.augment) (W.finish.code (port 0))

def lookup : Routine (9+K) 6 :=
  .seq (port 0) (W.launch (TicketTree.owner.bank 1)) (Atom.assignment (.copy (W.route 18) (port 6))).code

def add : Routine (9+K) 6 :=
  .seq (port 0) W.issue (Roster.boundInsert W.header)

def point : Routine (9+K) 6 := (Atom.assignment (.copy (W.route 18) (port 6))).code

def erase : Routine (9+K) 6 :=
  .seq (port 0) W.lookup (.seq (port 0) (Roster.edit W.header true (Roster.splice.code 7)) W.point)

theorem local_move {s t : Memory K 6} {b c : TicketBook}
    (old : TicketTree.Local h (W.saved ⟨s.extra,h⟩) d b)
    (at_ : TicketTree.At (Arena.project k) e c)
    (root : Columns.TreeMachine.root e.tree=Columns.TreeMachine.root d.tree)
    (count : c.next=b.next)
    (held : Roster.Held W.header s t) :
    TicketTree.Local k (W.saved ⟨t.extra,k⟩) e c := by
  have eq : (W.saved ⟨t.extra,k⟩).reg=(W.saved ⟨s.extra,h⟩).reg := by
    funext j
    let i := Fin.castAdd 1 j
    exact held (W.bank i) (W.live i) (W.points i) (W.arena i)
  refine ⟨at_,?_,?_⟩
  · unfold TicketTree.Numbers;rw [eq,count];exact old.count
  · rw [eq,root];exact old.root_

end Wiring

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Registry
