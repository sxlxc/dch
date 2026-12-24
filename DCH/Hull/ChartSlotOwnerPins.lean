module

public import DCH.Hull.ChartSlotOwnerLocated
import Mathlib.Tactic

/-! Origin pointers refer to the actual current occurrence cell. The first pointers and the threaded cells uniquely determine an active root’s ordered occurrences. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Lift
open PointerMachine HeapFrame Parametric Kinetic Epoch.Group Group.Native
open Merger.Physical (Extends)
open Outer (Block)
open Kinetic.Tournament
open Arena (front)
open scoped Classical

variable {σ : Type} {op : Merger.Operations σ}
  {rep : σ → Merger.Inputs → Merger.LocatorTable → Prop} {φ : σ → ℕ} {C : ℕ}
  {hs : Merger.Spec op rep φ C} {d : JoinDelete.Physical.Directory}
  {m w frame : Rows 6} {h j a : ℕ} {tab : Slot.Table h} {ids : List ℕ} {rs : List (Route h)}
  {cache : Cache (Block rep) h} {seed : Block rep} {event : Outer.Birth rep}
  {H : Rows 9} {mate : ℕ → ℕ} {events : List (Outer.Birth rep)} {js : List ℕ}
  {out : Block rep}


open Outer Catalog
variable {V : Type} {D : ℕ → ℕ} {hp : VerticalHeap V D} {db : Slot.Table (epochHeight j)}

namespace Owner
open IntervalTree
open Merger.Physical.BridgeCode (Script Atom ops assign)
open Buckets (Config)
variable {c : Config} {p : Point} {v : Tagged hs hp j} {s : Desk}
  {g : Point → ℕ} {book next after : Rows 6} {slot : Word} {ps : List Point}

variable {r u : Route (epochHeight j)} {e : Slot.Table (epochHeight j)}
  {K J : Rows 9} {k : Rows 6} {d' : JoinDelete.Physical.Directory}
  {xs ys : List Merger.Physical.Cell} {a b : Word}
  {S T : Finset Point} {i : ℕ}

def Pins (v : Tagged hs hp j) (db : Slot.Table (epochHeight j)) (g : Point → ℕ)
    (book m : Rows 6) (H : Rows 9) (d : JoinDelete.Physical.Directory) :=
  ∀r∈v.data.frame.epoch.head.ranks.flatten,
    ∀q : Root d H (v.data.frame.epoch.head.blocks.get r).lines (content m db r).block,
      ∀x∈q.cells,∃row,book.lookup (g x.point)=some row ∧ row 0=.ptr (db.addr r) ∧ row 1=.ptr x.addr

theorem Pins.position (old : Pins v db g book m H d)
    {t : Host 24} (ok : Occupied v d db ids t m w frame H mate) : Position v db g book := by
  intro r hr p hp
  obtain ⟨_,⟨q⟩⟩ := ok.roots _ hr
  rw [←q.hull.points] at hp
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hp
  obtain ⟨row,rd,found,_⟩ := old _ hr q _ hx
  exact ⟨_,rd,found⟩

theorem same_cells (src : Merger.Physical.Chain H 1 xs)
    (dest : Merger.Physical.Chain H 1 ys)
    (cursor : Merger.Physical.head xs=Merger.Physical.head ys)
    (pts : xs.map Merger.Physical.Cell.point=ys.map Merger.Physical.Cell.point) : xs=ys := by
  induction xs generalizing ys with
  | nil => cases ys <;> first | rfl | contradiction
  | cons x xs ih =>
    cases ys with
    | nil => contradiction
    | cons y ys =>
      obtain ⟨a,rd,start,tail,_,rest⟩ := src
      obtain ⟨b,rt,stop,next_,_,more⟩ := dest
      have addr := Word.ptr.inj cursor
      rw [addr] at rd
      cases Option.some.inj (rd.symm.trans rt)
      have base := Word.ptr.inj (start.symm.trans stop)
      obtain ⟨point,same⟩ := List.cons.inj pts
      have first_ : x=y := by cases x;cases y;congr
      rw [first_,ih rest more (tail.symm.trans next_) same]

theorem first_cell (q : Root d H S a) :
    FingerTree.Code.read H q.node 1=some (Merger.Physical.head q.cells) := by
  refine q.thread.forward.1.trans (congrArg some ?_)
  cases q.cells <;> rfl

theorem same_root (q : Root d H S a) (t : Root d' H T b) (addr : a=b)
    (labels : UpperChain S=UpperChain T) : q.cells=t.cells := by
  have eq : q.node=t.node := Word.ptr.inj (q.handle.symm.trans (addr.trans t.handle))
  have start := first_cell q
  rw [eq] at start
  exact same_cells q.thread.cells t.thread.cells (Option.some.inj (start.symm.trans (first_cell t)))
    (q.hull.points.trans (labels.trans t.hull.points.symm))

theorem kept_cells (q : Root d H S a) (t : Root d' K T b) (addr : a=b)
    (labels : UpperChain S=UpperChain T) (ext : Extends H J)
    (shield : Shield J K) : q.cells=t.cells := by
  have pts := q.hull.points.trans (labels.trans t.hull.points.symm)
  by_cases empty : q.cells=[]
  · rw [empty] at pts
    rw [empty]
    exact (List.map_eq_nil_iff.mp pts.symm).symm
  have eq : q.node=t.node := Word.ptr.inj (q.handle.symm.trans (addr.trans t.handle))
  have start := Merger.Physical.SourceSplice.Extends.read ext (first_cell q)
  have src := ext.chain q.thread.cells
  obtain ⟨v,rd,hd⟩ := Option.map_eq_some_iff.mp start
  have exposed : Exposed J v := by
    generalize q.cells=xs at empty hd src
    cases xs with
    | nil => contradiction
    | cons x xs =>
      obtain ⟨row,hit,_,ne,_⟩ := src
      exact ⟨hd.symm ▸ head_link _,Or.inr (Or.inl ⟨_,_,hd,hit,ne.symm ▸ head_link _⟩)⟩
  have saved := shield.full _ _ rd exposed
  have now : FingerTree.Code.read K t.node 1=some (Merger.Physical.head q.cells) :=
    Option.map_eq_some_iff.mpr ⟨_,eq ▸ saved,hd⟩
  exact same_cells (shield.chain src).1 t.thread.cells (Option.some.inj (now.symm.trans (first_cell t))) pts

end Owner
end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Lift
