module

public import DCH.Hull.ChartSlotPeelAnchorReplace
public import DCH.Hull.ChartSlotPeelShelterFast
import Mathlib.Tactic

/-! A manager stays attached to the same surviving handles, independent of the ambient caller heap. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Grove.Prepare
open PointerMachine Merger Merger.Physical Merger.Physical.BridgeCode FingerTree.Code
open Merger.Physical.SourceSplice
open scoped Classical

variable {h k : Storage} {w : Word} {ids xs : List ℕ}

open JoinDelete.Physical.ForkPath.Borrowed
open JoinDelete.Physical.ExtractorMove (Local)
open Merger.Physical.SharedHandle.Alignment (locate Item)
open Merger.Physical.SharedHandle.Creation (Ready)
open JoinDelete.Physical.ForkPath (Packet)
open JoinDelete.Physical.ForkPath.Borrowed.Compact
variable {D : JoinDelete.Physical.Directory} {s t : Store 16 9}
    {m : FingerTree.Code.Memory} {dir l r i : ℕ} {A B : List Cell} {es : List Item}
    {I : Inputs} {p : Point} {d : Bool} {L : List Point} {loc : Point → ℕ}


variable {P Q Y : List Cell} {first : Word}


namespace Charged
open PaperReplace.Direct.Junction.Gaps
open PaperReplace.Direct
open Merger.Physical.SharedHandle
variable {start : Point → ℕ}
structure Ledger where
  bank : Zig.Port.Store
  book : Merger.LocatorTable

def Ledger.valid (e : Ledger) (I : Inputs) (loc : Point → ℕ) :=
  Zig.Port.Good e.bank I loc e.book

def Ledger.phi (e : Ledger) := Books.potential e.bank.paper

def Ledger.live (e : Ledger) := 3*Books.ops.space e.bank.paper

variable {e e' : Ledger} {ticks high : ℕ}

theorem Ledger.valid.change (ok : e.valid I start) (eq : ∀p∈I.points,loc p=start p) :
    e.valid I loc := by
  refine ⟨ok.ready,ok.disjoint,?_⟩
  intro c n
  have fields := ok.attached c n
  refine ⟨fields.tags,?_,?_⟩
  · intro side q h
    have hit : q∈I.points := by
      cases side
      · exact Finset.mem_union_left _ (List.mem_toFinset.mpr h)
      exact Finset.mem_union_right _ (List.mem_toFinset.mpr h)
    exact (fields.map _ _ h).trans (eq q hit).symm
  intro q h
  rw [eq _ (upperVertices_subset _ (mem_upperChain.mp h))]
  exact fields.back _ h

theorem Ledger.valid.space (ok : e.valid I start) :
    e.live≤3*Books.rate*(1+I.left.length+I.right.length) := by
  rw [Ledger.live,Nat.mul_assoc]
  exact Nat.mul_le_mul_left _ (Books.live_bound ok.ready)

def nextLedger (e : Ledger) (I J : Inputs) (ans : CallResult Books.ResidentState)
    (links : Zig.Port.Table ans.state) : Ledger :=
  ⟨⟨ans.state,links⟩,Symbolic.successor e.bank.paper.base e.book I J ans.state.base⟩

local notation "fresh_" => (I.report (I.replace d p L))

def JoinCall (e : Ledger) (s : Store 16 9) (d : Bool) (p : Point) (L : List Point) (first : Word)
    (I : Inputs) (e' : Ledger) (t : Store 16 9) (ticks high : ℕ) :=
  ∃u,(supply.code 0).Runs (s.put 15 first) u 4 s.size ∧
  ∃ans : CallResult Books.ResidentState,∃links : Zig.Port.Table ans.state,∃v,
    (∃D dir l r A B es W Z loc,Zig.Port.Anchor.Invoked D (sector u) e.bank e.book
      dir l r A B es I (locate es) d p L W Z ans links v loc) ∧
    t=v.extend (hold u) ∧ e'=nextLedger e I (I.replace d p L) ans links ∧
    ticks=5+Zig.Port.Anchor.charge L.length ans ∧
    high=Zig.Port.Anchor.occupancy (sector u) e.bank L.length ans

end Charged
end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Grove.Prepare
