module

public import DCH.Hull.ChartSlotPeelAnchorSelect
public import DCH.Hull.ChartSlotGrovePeerSibling
public import DCH.Hull.ChartSlotGroveIndexWeighed
public import DCH.Hull.ChartSlotGrovePortalEntry
import Mathlib.Tactic

/-! The cold and resident branches have the same amortized charge and preserve both caches. -/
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
theorem Visit.keys (go : Visit v st s e c ticks high) :
    s.heap.keys⊆c.heap.keys := by
  obtain ⟨_,_,_,run⟩ := go
  cases st with
  | none =>
    obtain ⟨_,_,run,_⟩ := run
    exact Upward.growing_keys run climb_growing
  | some old => exact Climb.keys run

private theorem raise_first {n m a b d r u : ℕ}
    (pay : a+b≤(r+3000)*(1+n)+(r+3000)*m)
    (budget : r+3000≤u)
    (reserve : u*(1+n)≤d) :
    a+8+b≤d+u*m+8 := by
  have one := Nat.mul_le_mul_right (1+n) budget
  have two := Nat.mul_le_mul_right m budget
  omega

private theorem raise_hot {m a b d r u f : ℕ}
    (pay : a+b≤f+(r+1400)*m)
    (budget : r+3000≤u)
    (reserve : f≤d) :
    a+8+b≤d+u*m+8 := by
  have two := Nat.mul_le_mul_right m (show r+1400≤u by omega)
  omega

theorem visit (budget : lowerRate+3000≤rate)
    (mode : Attached v.pair st) (balance : creditAt rate v.before st ≤ reserve)
    (pending : Dormant v s.heap w) (curr : s.reg 8=.ptr v.y.addr)
    (win : Window d p v.chosen.lines v.nodeOf s)
    (active : From v.prior s.heap v.nodeOf p) :
    ∃e skip c ticks high,Visit v st s e c ticks high ∧
      ticks+e.phi≤reserve+rate*(1+(input_).length+(report_).length)+8 ∧
      high≤c.size+lowerSpace*(1+size_ v.before+(input_).length) ∧
      Went v w s c skip ∧ Scratch v c.heap ∧ Renewed v e c.heap := by
  have lookup := selection pending curr
  cases st with
  | none =>
    obtain ⟨e,bad,c,work,cap,init,paid,room,finish⟩ := ascend_first pending curr win active
    exact ⟨e,bad,c,_,cap,⟨lookup,work,rfl,init⟩,raise_first paid budget balance,room,finish⟩
  | some old =>
    obtain ⟨hot,ledger⟩ := mode
    obtain ⟨e,bad,c,work,cap,run,paid,room,ret,rest⟩ := ascend_managed ledger hot
      pending curr win (active _ v.selected_tree.current.thread) v.index.current
    refine ⟨e,bad,c,_,cap,⟨lookup,work,rfl,run⟩,raise_hot paid budget balance,?_,ret,rest⟩
    have amount := ret.size
    exact room.trans (max_le (Nat.add_le_add_right (by omega) _) (Nat.le_add_right ..))

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Grove.Prepare.Operand.Index.Priced
