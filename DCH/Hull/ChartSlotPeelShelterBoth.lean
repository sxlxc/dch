module

public import DCH.Hull.ChartSlotPeelShelterSingle
public import DCH.Hull.ChartSlotPeelMintPair
public import DCH.Hull.ChartSlotGroveLiftHandoff
public import DCH.Hull.ChartSlotGroveIndexSoloClosure
public import DCH.Hull.ChartSlotGrovePeerInitial
import Mathlib.Tactic

/-! Two physical singleton calls share one allocator and install distinct point handles. -/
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
def setup : Fragment :=
  ops [.assignment (.copy 22 36),.assignment (.copy 27 0),.assignment (.copy 28 1)]

def saved (s : Machine) := ((s.put 36 (s.reg 22)).put 0 (s.reg 27)).put 1 (s.reg 28)

def settle : Fragment := ops [.assignment (.copy 36 4),.assignment (.copy 22 36)]

def both : Descent.Program :=
  .seq 0 single (.seq 0 (setup.code 0) (.seq 0 single (settle.code 0)))

variable {q : Point}

set_option maxRecDepth 4096 in
theorem both_runs (hs : Merger.Spec op rep φ C) (d : JoinDelete.Physical.Directory)
    (ok : Descent.Ready src H mate m frame) (closed : Lift.Closed H) (old : ranks⊆H.keys)
    (x : src.reg 0=.scalar p.1) (y : src.reg 1=.scalar p.2)
    (x' : src.reg 27=.scalar q.1) (y' : src.reg 28=.scalar q.2) (ne : p≠q) :
    ∃u k J next,∃e : JoinDelete.Physical.Directory,∃i j A B,both.Runs src u 663 (src.size+12) ∧
      Descent.Ready u J next k frame ∧ Kept H m mate J k next ∧ Lift.Closed J ∧
      Extends H J ∧ (∀r,r≠p → r≠q → e.base r=d.base r) ∧
      InstalledTree hs ranks e J ((BlockState.primary hs).singleton p).ret i A 0 ∧
      InstalledTree hs ranks e J ((BlockState.primary hs).singleton q).ret j B 0 ∧
      u.reg 4=.ptr i ∧ u.reg 36=.ptr j := by
  obtain ⟨a,m₁,H₁,f,i,r,t,go,ready_,kept,alive,ext,_,one,ra,_,_,_,xx,yy⟩ :=
    single_runs hs d ok closed old x y
  let d₁ := withLeaf d p i r t
  have step : setup.exec a=some (saved a) := rfl
  have next_ : Descent.Ready (saved a) H₁ f m₁ frame :=
    ⟨ready_.heap,ready_.dis,ready_.packed_,ready_.release⟩
  obtain ⟨b,k,J,next,j,s,z,back,end_,keep,closed_,more,_,two,rb,_,_,old_,_⟩ :=
    single_runs hs d₁ next_ alive one.family.controller (p:=q) (xx.trans x') (yy.trans y')
  let v := (b.put 4 (b.reg 36)).put 36 (b.reg 22)
  have finish : settle.exec b=some v := rfl
  have full := Routine.seq_runs 0 go (Routine.seq_runs 0 (setup.sound 0 step).1
    (Routine.seq_runs 0 back (settle.sound 0 finish).1))
  have first := go.output_size
  have bound : (saved a).size=a.size := rfl
  have last : b.size≤(saved a).size+6 := back.output_size
  have cost : setup.cost+settle.cost=10 := by decide
  refine ⟨v,k,J,next,withLeaf d₁ q j s z,i,j,_,_,full.mono (by omega) (by omega),
    ⟨end_.heap,end_.dis,end_.packed_,end_.release⟩,kept.trans keep,closed_,ext.trans more,
    ?_,(one.extend more).change ?_,two,old_.trans ra,rb⟩
  · intro a left right
    exact (Function.update_of_ne right _ _).trans (Function.update_of_ne left _ _)
  intro a h
  rw [show ((BlockState.primary hs).singleton p).ret.lines={p} from
    (BlockState.primary hs).leaf_set p] at h
  cases Finset.mem_singleton.mp h
  exact Function.update_of_ne ne _ _

end FreshSlot

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Grove.Prepare.Operand.Index
