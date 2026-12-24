module

public import DCH.Hull.ChartSlotPeelAnchorDispatch
import Mathlib.Tactic

/-! Account for every call, vertical write and packet allocation on the indexed splice. -/
@[expose] public section
noncomputable section
namespace DCH.JoinDelete.Physical.ForkPath.Borrowed
open PointerMachine FingerTree.Code FingerTree.Code.Flow Merger Merger.Physical SourceSplice SharedHandle SharedHandle.Alignment SharedHandle.Creation TwoSource
open Merger.Publish (Allocated)
open ExtractorMove (Local)
open scoped Classical

variable {h k : Storage} {c x : Cell} {i : ℕ} {xs ys : List Cell} {m n : Memory}
open SharedHandle.Register
variable {I : Inputs} {dir l r : ℕ} {A B : List Cell} {es : List Item} {D : Physical.Directory}
  {d : Bool} {p : Point} {L : List Point} {s : Local} {a u v : Memory}
  {pre post : List Cell} {old : Cell} {ids : Cell → ℕ} {pkt : List (Point × ℕ)}
  {st : Transition d a m u v n I dir l r A B es pre old post xs ids pkt}
variable {w : Memory}
open Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Grove.Prepare.Operand.Index (Anchors)
open Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Grove.Prepare.Operand
open Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Wire (pair)
variable {W Z Y : List Cell} {end_ : Word}

namespace Compact
open BridgeCode
variable {loc start : Point → ℕ} {left arc right : List Point} {J : Inputs}
local notation "target_" => (I.replace d p L)
local notation "fresh_" => (I.report target_)
local notation "first_" => (RemovalModel.chain d A B pre xs post false)
local notation "second_" => (RemovalModel.chain d A B pre xs post true)



namespace Zig.Port.Anchor
open March Trim
variable {t : Local}
open PaperReplace PaperReplace.Direct
open Junction.Gaps
open Junction.Gaps.Books (ResidentState)
variable {bank : Port.Store} {book : LocatorTable} {ans : CallResult ResidentState}
  {links : Table ans.state}
local notation "afterBook_" => (Symbolic.successor bank.paper.base book I target_ ans.state.base)

open Compact.Init

open RimDelete (visible_count count_delta)
local notation "run_" => Invoked D s bank book dir l r A B es I start d p L W Z ans links t loc
def charge (n : ℕ) (ans : CallResult ResidentState) := Port.clock n ans+11*n+10
def occupancy (s : Local) (bank : Port.Store) (n : ℕ) (ans : CallResult ResidentState) :=
  Port.peak s bank n ans+11*n+10
def rate (r : ℕ) := r+250
def capacity (r : ℕ) := 7*r+500

theorem covers (n : ℕ) (ans : CallResult ResidentState) :
    let m := ans.output.length
    9+(18*n+2)+12+ans.time+(48*n+86)+(71*n+26*m+23)+1+(m+1)*fee+deliveryCost m ≤
      charge n ans := by
  have le := clock_covers n ans
  unfold charge
  omega

private theorem paid {n z a b c r : ℕ} (h : a+b≤c+r*(1+n+z)) :
    a+240+126*n+94*z+11*n+10+b≤c+rate r*(1+n+z) := by
  rw [rate,Nat.add_mul];omega

theorem Invoked.paid (step_ : run_) :
    charge L.length ans+Books.potential ans.state ≤
      Books.potential bank.paper+rate Books.rate*(1+L.length+(fresh_).length) := by
  obtain ⟨_,order,_,bound,_⟩ :=
    Books.replace_correct step_.prior.ready step_.legal step_.manager
  rw [charge,Port.clock,order,List.length_map]
  rw [order,List.length_map] at bound
  exact Anchor.paid bound

private theorem room {a b k r n m t u : ℕ}
    (tmp : a≤r*(1+n+m)) (prev : b≤r*(1+n))
    (fresh : k≤r*(1+t)) (visible : u≤t)
    (delta : t+1=n+m) (s : ℕ) :
    s+a+3*b+3*k+240+126*m+94*u+11*m+10≤s+capacity r*(1+n+m) := by
  have bound := fresh.trans (Nat.mul_le_mul_left r (show 1+t≤1+n+m by omega))
  have old := prev.trans (Nat.mul_le_mul_left r (show 1+n≤1+n+m by omega))
  rw [capacity,Nat.add_mul,Nat.mul_assoc]
  omega

theorem Invoked.space (step_ : run_) :
    occupancy s bank L.length ans ≤
      s.size+capacity Books.rate*(1+RimDelete.count I+L.length) := by
  obtain ⟨rep,order,_,_,cap⟩ :=
    Books.replace_correct step_.prior.ready step_.legal step_.manager
  have prev := Books.live_bound step_.prior.ready
  have fresh := Books.live_bound rep
  have delta := count_delta (Symbolic.Rep.legal step_.prior.ready) step_.legal
  have visible : ans.output.length≤RimDelete.count target_ := by
    rw [order,List.length_map]
    exact (List.length_filter_le _ _).trans (visible_count _)
  rw [Nat.add_assoc 1] at prev fresh
  rw [Nat.add_assoc 1 I.left.length I.right.length] at cap
  exact room cap prev fresh visible delta s.size

end Zig.Port.Anchor

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed
