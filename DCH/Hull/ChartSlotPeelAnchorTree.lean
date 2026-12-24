module

public import DCH.Hull.ChartSlotPeelAnchorVisit
public import DCH.Hull.ChartSlotGrovePeerSibling
public import DCH.Hull.ChartSlotGroveIndexWeighed
public import DCH.Hull.ChartSlotGrovePortalEntry
import Mathlib.Tactic

/-! Each represented pair has its own persistent book and explicit payment for initial installation. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Grove.Prepare.Operand.Index.Priced
open PointerMachine HeapFrame Kinetic JoinDelete.Physical
open Merger.Physical (Extends head)
open Merger.Physical.SourceSplice (Thread setField set_keys set_read Links nextAt build_chain)
open Merger.Physical.BridgeCode (Script Atom ops assign)
open Merger.Physical.SharedHandle (base_copy)
open Merger.Physical.SharedHandle.Retained (read_live)
open Wire (pair Vertex)
open scoped Classical

variable {H J K : Rows 9} {i j k node child leaf root : ℕ}
  {d : JoinDelete.Physical.Directory} {A B X Y : List Vertex} {S T : Finset Point}
  {x y : Vertex} {lo hi : Word} {s t : Store 16 9} {p : Point}

open Merger.Physical (Base)
open JoinDelete.Physical.ForkPath.Borrowed
open SingletonEdit.Upper (side)
open Wire (Scanned)

variable {σ : Type} {op : Merger.Operations σ}
  {rep : σ → Merger.Inputs → Merger.LocatorTable → Prop} {φ : σ → ℕ} {C : ℕ}
  {hs : Merger.Spec op rep φ C} {ranks : Finset ℕ} {v : Layer hs ranks d p H}
  {I : Merger.Inputs} {loc name : Point → ℕ} {dir ll rr : ℕ}
  {P Q U V E F Z W : List Vertex} {skipped : List Point}
  {b a c u : Store 16 9} {w : Word}

local notation "report_" => (packet v.lines p)
local notation "lowerRows" => v.pair.fork.lowerCache
local notation "upperRows" => v.pair.fork.upperCache

open Parametric
open Outer (Block)


variable {L D : Rows 9} {n : ℕ} {out prior : Block rep} {z : Vertex}
  {Sound : Rows 9 → Rows 9 → Finset Point → Prop}


variable {l : Block rep}
open JoinDelete.Physical.JoinFork (extends_mem)
variable {work : ℕ} {xs : List (Finset Point)}


open JoinDelete.ReplyPath (credit)
variable {funds held leftCash rightCash reserve before after : ℕ}

open Charged (Ledger)
open Compact.Zig.RimDelete (count_delta visible_count)
open JoinDelete (inputsAt)
open Merger.Physical.PaperReplace.Direct.Junction.Gaps
local notation "size_" => Compact.Zig.RimDelete.count
local notation "lowerRate" => (Compact.Zig.Port.Anchor.rate Books.rate)
local notation "lowerSpace" => (Compact.Zig.Port.Anchor.capacity Books.rate)
local notation "input_" => (packet v.chosen.lines p)
variable {e e' : Ledger} {ticks high : ℕ}
variable {rate : ℕ} {st : Option Ledger}

variable {r : Block rep}
inductive Archive
  | empty
  | fork (st : Option Ledger) (lo hi : Archive)

def plug (side : Bool) (st : Option Ledger) (peer current : Archive) : Archive :=
  if side then .fork st peer current else .fork st current peer

variable {db da lb rb : Archive}

inductive Tree (rate : ℕ) (hs : Merger.Spec op rep φ C) (ranks : Finset ℕ)
    (d : JoinDelete.Physical.Directory) :
    Rows 9 → Block rep → ℕ → List Merger.Physical.Cell → Archive → ℕ → Prop
  | tip {funds : ℕ} {H : Rows 9} {l : Block rep} {i : ℕ} {A : List Merger.Physical.Cell} (live : At d H l.lines i A) (mem : Boundary ranks ∅ l H i A) :
      Tree rate hs ranks d H l i A .empty funds
  | branch {st : Option Ledger} {lb rb : Archive} {funds leftCash rightCash reserve : ℕ} {H J : Rows 9} {l r : Block rep} {i j : ℕ} {A B : List Merger.Physical.Cell} {child leaf root : ℕ}
      {out : Block rep} (points : out.lines=l.lines∪r.lines) (size : out.weight=l.weight+r.weight)
      (balanced : l.weight=r.weight)
      (fork : Wire.Mounted H J d l.lines r.lines A B i j child leaf root)
      (left : Tree rate hs ranks d H l i A lb leftCash)
      (right : Tree rate hs ranks d H r j B rb rightCash)
      (apart : Disjoint l.lines r.lines)
      (live : At d J (l.lines∪r.lines) root fork.fork.upper)
      (index : Indexed fork)
      (mode : 2<out.weight → Attached fork st ∧ creditAt rate (inputsAt false l.lines r.lines) st≤reserve)
      (supply : leftCash+rightCash+rate*credit (l.lines∪r.lines)+reserve≤funds) :
      Tree rate hs ranks d J out root fork.fork.upper (.fork st lb rb) funds


theorem Tree.family (t : Tree rate hs ranks d H l node X db funds) :
    Family hs ranks ∅ d H l node X := by
  induction t with
  | tip a b => exact .tip a b (Finset.empty_subset _)
  | branch pts size balanced fork _ _ dis live index _ _ ihl ihr =>
    exact .branch pts size balanced fork ihl ihr dis live index


theorem Tree.tiny (t : Family hs ranks ∅ d H l node X) (size : l.weight≤1) :
    Tree rate hs ranks d H l node X .empty 0 := by
  cases t with
  | tip a b _ => exact .tip a b
  | branch _ wt _ _ left right _ _ _ =>
    have := left.positive
    have := right.positive
    omega

theorem Tree.small (t : Family hs ranks ∅ d H l node X) (size : l.weight=2) :
    Tree rate hs ranks d H l node X (.fork none .empty .empty) (rate*credit l.lines) := by
  cases t with
  | tip a b _ => rw [b.unit] at size;omega
  | branch pts wt balanced fork left right dis live index =>
    exact .branch (reserve:=0) pts wt balanced fork (tiny left (by omega)) (tiny right (by omega))
      dis live index (fun h => False.elim (by omega)) (by rw [pts];omega)


theorem Tree.cold (fork : Wire.Mounted H J d l.lines r.lines A B i j child leaf root)
    (left : Tree rate hs ranks d H l i A lb leftCash)
    (right : Tree rate hs ranks d H r j B rb rightCash)
    (apart : Disjoint l.lines r.lines) (live : At d J (l.lines∪r.lines) root fork.fork.upper)
    (index : Indexed fork) (balanced : l.weight=r.weight)
    (points : out.lines=l.lines∪r.lines) (size : out.weight=l.weight+r.weight) :
    Tree rate hs ranks d J out root fork.fork.upper (.fork none lb rb)
      (leftCash+rightCash+rate*credit (l.lines∪r.lines)+rate*(1+size_ (inputsAt false l.lines r.lines))) :=
  .branch points size balanced fork left right apart live index (fun _ => ⟨trivial,le_rfl⟩) le_rfl

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Grove.Prepare.Operand.Index.Priced
