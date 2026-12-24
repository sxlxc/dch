module

public import DCH.JoinDelete.ExtractorRouteFrame
import Mathlib.Tactic

/-! Keeping two resident mergers on the same heap. The two books and all private addresses are invariant under changes to the caller frame. -/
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

variable {k : Storage} {x : Cell} {xs A B : List Cell} {es : List Item}
open ExtractorInstall (cacheRows ready_copy)
open ForkPath.Borrowed

/-- One resident merger. Its two logical views share physical addresses. -/
structure Site where
  dir : ℕ
  l : ℕ
  r : ℕ
  current : History.State
  manager : Port.Store
  slots : LocatorTable

namespace Site

variable {x y : Site}
abbrev heap (x : Site) := x.current.heap
abbrev input (x : Site) := x.current.input
abbrev handle (x : Site) := x.current.loc
abbrev free (x : Site) := outside x.dir x.l x.r x.current
abbrev frame (x : Site) := caller x.dir x.l x.r x.current
abbrev data (x : Site) := cache x.current x.manager x.slots
abbrev Valid (D : Physical.Directory) (x : Site) :=
  Ready D x.frame x.dir x.l x.r x.current x.manager x.slots
abbrev Slot (x : Site) (p : Point) (i : ℕ) :=
  Published x.heap x.dir x.l x.r x.current.a x.current.b x.input x.handle p i

def movedTo (x : Site) (h : Storage) := {x with current:={x.current with heap:=h}}

theorem data_over (x : Site) (h : Storage) : (x.movedTo h).data=x.data := rfl

def Separated (x y : Site) := ∀i,x.free i ∨ y.free i

def Bases (D : Physical.Directory) (x : Site) (dir : ℕ) :=
  ∀p∈x.input.points,D.base p≠dir

def Visible (x y : Site) :=
  ∀p∈x.input.visible,∃i,x.Slot p i ∧ y.free i

structure Pair (D : Physical.Directory) (x y : Site) : Prop where
  left : Valid D x
  right : Valid D y
  same : x.heap=y.heap
  private_ : Separated x y
  leftBases : Bases D x y.dir
  rightBases : Bases D y x.dir
  leftSlots : Visible x y
  rightSlots : Visible y x

theorem Pair.flip (ok : Pair D x y) : Pair D y x :=
  ⟨ok.right,ok.left,ok.same.symm,fun i => (ok.private_ i).symm,
    ok.rightBases,ok.leftBases,ok.rightSlots,ok.leftSlots⟩

theorem private_live (ok : Valid D x) (bad : ¬x.free i) : i∈x.heap.keys :=
  by_contra fun free => bad (ok.outside_free free)

theorem moved (ok : Valid D x) (k : Storage)
    (fixed : ∀i,¬x.free i → k.lookup i=x.heap.lookup i)
    (bases : ∀c∈x.current.a++x.current.b,Base k c)
    (slots : ∀p∈x.input.visible,∃i,(x.movedTo k).Slot p i) :
    Valid D (x.movedTo k) := by
  obtain ⟨reg,es,pre,names⟩ := ok.physical.resident.1.expose
  have eq (i) (hi : i∈cacheRows x.dir x.l x.r x.current.a x.current.b es) :
      k.lookup i=x.heap.lookup i := fixed i (fun free => External.actual pre names free hi)
  have ready := ready_copy pre eq bases
  have state := Paper.Refresh.carry_links pre ok.physical.resident ready names
    (fun v hv => eq _ (List.mem_append_right _ (List.mem_map_of_mem hv)))
  exact ⟨⟨state,caller_ext,fun _ hi => (caller_keys.mp hi).2,slots⟩,ok.routing⟩

end Site

end Routed

end DCH.JoinDelete.Physical.ExtractorGate
