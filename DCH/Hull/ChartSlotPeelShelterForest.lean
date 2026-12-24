module

public import DCH.Hull.ChartSlotPeelShelterAdaptive
public import DCH.Hull.ChartSlotGrovePeerSibling
public import DCH.Hull.ChartSlotGroveIndexWeighed
public import DCH.Hull.ChartSlotGrovePortalEntry
import Mathlib.Tactic

/-! Retain the physical link mode above the terminal pair, including after arbitrary deletions. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Grove.Prepare.Operand.Index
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
def Loaded (q : Wire.Mounted H J d S T A B i j child leaf root) (fee : ℕ) :=
  (Initial q ∧ 392*(UpperChain (S∪T)).length≤fee) ∨ Online q

theorem Loaded.current {q : Wire.Mounted H J d S T A B i j child leaf root}
    (record : Loaded q reserve) : Initial q ∨ Online q := record.imp And.left id

theorem Loaded.bound {q : Wire.Mounted H J d S T A B i j child leaf root}
    (record : Loaded q reserve) : pendingCredit q≤reserve := by
  unfold pendingCredit
  split
  · exact Nat.zero_le _
  next h => exact (record.resolve_right h).2

inductive InstalledTree (hs : Merger.Spec op rep φ C) (ranks : Finset ℕ)
    (d : JoinDelete.Physical.Directory) :
    Rows 9 → Block rep → ℕ → List Merger.Physical.Cell → ℕ → Prop
  | tip {funds : ℕ} {H : Rows 9} {l : Block rep} {i : ℕ} {A : List Merger.Physical.Cell} (live : At d H l.lines i A) (mem : Boundary ranks ∅ l H i A) :
      InstalledTree hs ranks d H l i A funds
  | branch {funds leftCash rightCash reserve : ℕ} {H J : Rows 9} {l r : Block rep} {i j : ℕ} {A B : List Merger.Physical.Cell} {child leaf root : ℕ}
      {out : Block rep} (points : out.lines=l.lines∪r.lines) (size : out.weight=l.weight+r.weight)
      (balanced : l.weight=r.weight)
      (fork : Wire.Mounted H J d l.lines r.lines A B i j child leaf root)
      (left : InstalledTree hs ranks d H l i A leftCash)
      (right : InstalledTree hs ranks d H r j B rightCash)
      (apart : Disjoint l.lines r.lines)
      (live : At d J (l.lines∪r.lines) root fork.fork.upper)
      (index : Indexed fork)
      (mode : 2<out.weight → Loaded fork reserve)
      (supply : leftCash+rightCash+7000*credit (l.lines∪r.lines)+7*reserve≤funds) :
      InstalledTree hs ranks d J out root fork.fork.upper funds


theorem InstalledTree.family (t : InstalledTree hs ranks d H l node X funds) :
    Family hs ranks ∅ d H l node X := by
  induction t with
  | tip a b => exact .tip a b (Finset.empty_subset _)
  | branch pts size balanced fork _ _ dis live index _ _ ihl ihr =>
    exact .branch pts size balanced fork ihl ihr dis live index


theorem InstalledTree.tiny (t : Family hs ranks ∅ d H l node X) (size : l.weight≤1) :
    InstalledTree hs ranks d H l node X 0 := by
  cases t with
  | tip a b _ => exact .tip a b
  | branch _ wt _ _ left right _ _ _ =>
    have := left.positive
    have := right.positive
    omega

theorem InstalledTree.small (t : Family hs ranks ∅ d H l node X) (size : l.weight≤2) :
    InstalledTree hs ranks d H l node X (7000*credit l.lines) := by
  cases t with
  | tip a b _ => exact .tip a b
  | branch pts wt balanced fork left right dis live index =>
    exact .branch (reserve:=0) pts wt balanced fork (tiny left (by omega)) (tiny right (by omega))
      dis live index (fun h => False.elim (by omega)) (by rw [pts];omega)

theorem InstalledTree.join {r : Block rep}
    (fork : Wire.Mounted H J d l.lines r.lines A B i j child leaf root)
    (left : InstalledTree hs ranks d H l i A leftCash) (right : InstalledTree hs ranks d H r j B rightCash)
    (apart : Disjoint l.lines r.lines) (live : At d J (l.lines∪r.lines) root fork.fork.upper)
    (setup : InstalledPair fork) (balanced : l.weight=r.weight) :
    InstalledTree hs ranks d J ((BlockState.primary hs).join l r).ret root fork.fork.upper
      (leftCash+rightCash+7000*credit (l.lines∪r.lines)+2744*(UpperChain (l.lines∪r.lines)).length) :=
  .branch (reserve:=392*(UpperChain (l.lines∪r.lines)).length) ((BlockState.primary hs).join_set _ _ apart)
    ((BlockState.primary hs).join_weight _ _) balanced fork left right apart live setup.1
    (fun _ => setup.2.imp (fun cold => ⟨cold,le_rfl⟩) id) (by omega)

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Grove.Prepare.Operand.Index
