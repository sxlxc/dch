module

public import DCH.Hull.ChartEpochTicketConsume
public import DCH.Hull.ChartEpochTicketWiring
import Mathlib.Tactic

/-! An explicit fixed register layout. The erase callee can share scratch space with the publication callee since only one runs per command. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Journal.Controller
open PointerMachine HeapFrame Parametric Kinetic IntervalTree Outer.Catalog
open scoped Classical

variable {σ : Type} {ops : Merger.Operations σ}
  {rep : σ → Merger.Inputs → Merger.LocatorTable → Prop} {φ : σ → ℕ} {C : ℕ}
  {hs : Merger.Spec ops rep φ C} {V : Type} {D : ℕ → ℕ} {hp : Parametric.Heap V D}
  {j K : ℕ} {X : Index hp} {mono : Monotone D} {P : Controller hs hp K}

open Slot.Primary.Lift
open Buckets (Config)
open Buckets.Lines (Bench)
variable {W : Epoch.Registry.Wiring K} {a : State hs hp j} {cr : ℕ}
  {s t : Memory K 6} {h frame : Rows 6} {p : Point}


variable {Z : Bank P.wiring} {m : Store K 6}


open Buckets.Lines (Outside Contacts)
open Epoch.Group
variable {full : Bench} {after : Rows 6}


variable {cmd : SCall} {cs : List SCall} {links : Buckets.Lines.Links}
  {G : Driver K} {Y : Bank W} {idx : IndexState hp}

open Buckets (Fleet)
open IntervalTree.BucketMemory.Native (Joint Aligned Transition roomPeak roomCost)
open IntervalTree.BucketMemory (Valid Distinct)
variable {c : Config} {i l : ℕ} {f g : Fleet} {k : Rows 6} {r : Driver.Row}

variable {S : Scratch Y} {v : Roster.Image a} {addr : Address → ℕ} {td : TicketTree.Directory}

namespace Scratch

def build (f : Fin 66 ↪ Fin K) (tmp : Fin 39 ↪ Fin K)
    (apart : ∀i j,tmp i≠f j) : Scratch (Bank.build f) where
  work := tmp
  ranks i l := apart i (Fin.castAdd 27 l)
  tickets i l := apart i ⟨39+l.val,by omega⟩
  count i := apart i 63
  points i := apart i 64
  release i := apart i 65

def io (f : Fin (39+66) ↪ Fin K) : Fin 66 ↪ Fin K :=
  ⟨fun j => f (Fin.natAdd 39 j),by
    intro i j eq
    have same := congrArg Fin.val (f.injective eq)
    exact Fin.ext (Nat.add_left_cancel same)⟩

def local_ (f : Fin (39+66) ↪ Fin K) : Fin 39 ↪ Fin K :=
  ⟨fun j => f (Fin.castAdd 66 j),fun _ _ eq => Fin.ext (congrArg (fun l : Fin (39+66) => l.val) (f.injective eq))⟩

def circuit (f : Fin (39+66) ↪ Fin K) : Scratch (Bank.build (io f)) :=
  build (io f) (local_ f) (by
    intro i j eq
    have same := congrArg Fin.val (f.injective eq)
    change i.val=39+j.val at same
    omega)

def driver (S : Scratch Y) (publish : Routine (9+K) 6) : Driver K :=
  ⟨Y.saved 19,publish,S.remove⟩

end Scratch

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Journal.Controller
