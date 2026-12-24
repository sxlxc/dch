module

public import DCH.Hull.ChartSlotPeelShelterBuild
public import DCH.Hull.ChartSlotPeelMintPair
public import DCH.Hull.ChartSlotGroveLiftHandoff
public import DCH.Hull.ChartSlotGroveIndexSoloClosure
public import DCH.Hull.ChartSlotGrovePeerInitial
import Mathlib.Tactic

/-! Start with empty memory and retain the same concrete chart through any legal pair history. -/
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

namespace FreshSlot
open Descent (Fragment)
variable {q : Point} {ps : List Point}

def ports (p q : Point) : Machine :=
  ⟨fun i => if i=0 then .scalar p.1 else if i=1 then .scalar p.2 else
    if i=27 then .scalar q.1 else if i=28 then .scalar q.2 else .nil,∅⟩

theorem blank (p q : Point) : Descent.Ready (ports p q) ∅ (fun _ => 0) ∅ ∅ ∧ Lift.Closed ∅ := by
  have rel : Slot.Release ∅ ((ports p q).reg 25) := by
    refine ⟨[],?_,List.nodup_nil,?_,rfl⟩
    · exact True.intro
    simp
  exact ⟨⟨by simp [ports],Finmap.disjoint_empty _, Packed.empty ∅,rel⟩,by simp [Lift.Closed]⟩

open LinkedState (Legal Many search outputLength)

theorem from_null (hs : Merger.Spec op rep φ C) (ne : p≠q) (legal : Legal {p,q} ps) :
    let z := two hs p q
    ∃e node,∃a b : LinkedState hs ∅ e ∅ node,∃work peak,
      build.Runs (ports p q) a.mem (938*z.time+734) (12+6*z.time) ∧
      a.mem.reg 4=.ptr node ∧ a.block=z.ret ∧ a.lines={p,q} ∧
      Many hs ∅ e ∅ node a ps b work peak ∧ b.lines={p,q}\ps.toFinset ∧

      938*z.time+734+work+b.funds+13144*outputLength {p,q} ps+7700*ps.length+
        400*max (12+6*z.time) peak≤4710*z.time+117534+2240*search {p,q} ps := by
  let d : JoinDelete.Physical.Directory := ⟨fun _=>0,fun _=>0,fun _=>none⟩
  obtain ⟨ok,closed⟩ := blank p q
  obtain ⟨e,node,a,run,root,set_,points,_,_,cost⟩ := ready_pair hs d ok closed
    (Finset.empty_subset _) (p:=p) (q:=q) rfl rfl rfl rfl ne
  obtain ⟨b,work,peak,history⟩ := a.sequence (points.symm ▸ legal)
  have h : (ports p q).size=0 := by simp [ports,Store.size]
  rw [h,zero_add] at run
  refine ⟨e,node,a,b,work,peak,run,root,set_,points,history,?_,?_⟩
  · rw [history.result.1,points]
  have bill := history.bill
  rw [points] at bill
  have cap := run.output_size
  have le := history.start
  let z := two hs p q
  have full : max (12+6*z.time) peak+a.mem.size≤12+6*z.time+peak := by
    dsimp [z]
    rcases le_total (12+6*(two hs p q).time) peak with h|h
    · rw [max_eq_right h];omega
    rw [max_eq_left h];omega
  linarith only [bill,cost,full]

end FreshSlot
end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Grove.Prepare.Operand.Index
