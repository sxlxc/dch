module

public import DCH.Hull.ChartSlotPeelShelterMeter
public import DCH.Hull.ChartSlotPeelMintPair
public import DCH.Hull.ChartSlotGroveLiftHandoff
public import DCH.Hull.ChartSlotGroveIndexSoloClosure
public import DCH.Hull.ChartSlotGrovePeerInitial
import Mathlib.Tactic

/-! One physical join followed by arbitrary visible requests with the same rank rows. -/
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

open Descent (Machine Untouched marker Search)
open Lift (Kept)
open SingletonEdit.Join (potential)
variable {src dst end_ : Machine} {m k frame : Rows 6} {mate : ℕ → ℕ}
  {e : Destination hs ranks d p K}

open Upward (reports)

open Upward (price prepaid activation)
open JoinDelete.ReplyPath (remaining credit balance)
variable {coins : ℕ} {a₁ a₂ : ExtractorMove.Mem}

open JoinDelete.ReplyPath (credit)
variable {funds held leftCash rightCash reserve : ℕ}

open Peeling
variable {r : Block rep} {src_ dst_ : Lift.Host 16}
local notation "indexJoin" => Prepare.Operand.Index.join

variable {a₀ b₀ : LinkedState hs ranks d frame node}
open LinkedState (Many Legal outputLength search)

variable {ps : List Point}

private theorem first_account {a b x y t w u v p peak n L D : ℕ}
    (initial : 134*t+x≤a+b+1506*t+56000*w)
    (open_ : v≤u+6*t) (entry : v≤peak)
    (history : p+y+13144*L+7700*n+400*peak≤x+2240*D+400*v) :
    938*t+70+p+y+13144*L+7700*n+400*max (u+6*t) peak ≤
      a+b+4710*t+70+56000*w+2240*D+400*u := by
  have cap : max (u+6*t) peak+v≤u+6*t+peak := by
    rcases le_total (u+6*t) peak with h|h
    · rw [max_eq_right h];omega
    rw [max_eq_left h];omega
  linarith only [initial,history,cap]

theorem after_join
    (one : InstalledTree hs ranks d H l i A leftCash) (two : InstalledTree hs ranks d H r j B rightCash)
    (left : Present l) (right : Present r) (dis : Disjoint l.lines r.lines)
    (balanced : l.weight=r.weight)
    (ok : Descent.Ready src H mate m frame) (closed : Lift.Closed H)
    (lhs : src.reg 4=.ptr i) (rhs : src.reg 36=.ptr j)
    (legal : Legal (l.lines∪r.lines) ps) :
    let z := (BlockState.primary hs).join l r
    let S := l.lines∪r.lines
    ∃node,∃a b : LinkedState hs ranks d frame node,∃time peak,
      Mint.pair.Runs src a.mem (938*z.time+70) (src.size+6*z.time) ∧
      a.mem.reg 4=.ptr node ∧ a.block=z.ret ∧
      Many hs ranks d frame node a ps b time peak ∧
      b.lines=S\ps.toFinset ∧ Kept H m mate b.H b.packed b.mate ∧
      938*z.time+70+time+b.funds+13144*outputLength S ps+7700*ps.length+
        400*max (src.size+6*z.time) peak ≤
        leftCash+rightCash+4710*z.time+70+56000*(l.weight+r.weight)+2240*search S ps+400*src.size := by
  obtain ⟨u,k,J,next,node,Y,fuel,run,ready_,kept,alive,_,_,tree,top,_,due⟩ :=
    linked_pair_runs one two left right dis balanced ok closed lhs rhs
  have size : 1<((BlockState.primary hs).join l r).ret.weight := by
    have positive := one.family.positive
    have amount : ((BlockState.primary hs).join l r).ret.weight=l.weight+r.weight :=
      (BlockState.primary hs).join_weight l r
    omega
  let a : LinkedState hs ranks d frame node := ⟨u,_,Y,fuel,J,next,k,tree,ready_,alive,size⟩
  have eq : a.lines=l.lines∪r.lines := (BlockState.primary hs).join_set l r dis
  obtain ⟨b,time,peak,history⟩ := a.sequence (eq.symm ▸ legal)
  refine ⟨node,a,b,time,peak,run,top,rfl,history,?_,kept.trans history.result.2,?_⟩
  · rw [history.result.1,eq]
  have bill := history.bill
  rw [eq] at bill
  exact first_account due run.output_size history.start bill

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Grove.Prepare.Operand.Index
