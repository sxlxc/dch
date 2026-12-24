module

public import DCH.Hull.ChartSlotPeelShelterConvex
public import DCH.Hull.ChartSlotPeelMintPair
public import DCH.Hull.ChartSlotGroveLiftHandoff
public import DCH.Hull.ChartSlotGroveIndexSoloClosure
public import DCH.Hull.ChartSlotGrovePeerInitial
import Mathlib.Tactic

/-! Physical initialization composes singleton insertion, cached joins, and repeatable charged deletions. -/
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
theorem packed_join (one : InstalledTree hs ranks d H l i A leftCash) (two : InstalledTree hs ranks d H r j B rightCash)
    (left : Present l) (right : Present r) (dis : Disjoint l.lines r.lines)
    (initial : Lift.Start src_ m frame H mate)
    (first : src_.reg 12=.ptr i) (second : src_.reg 15=.ptr j)
    (balanced : l.weight=r.weight) :
    let z := (BlockState.primary hs).join l r
    ∃t k K next node X fuel,(Lift.program indexJoin).Runs src_ t (938*z.time) (src_.size+6*z.time) ∧
      Lift.Start t k frame K next ∧ Kept H m mate K k next ∧ Extends H K ∧
      InstalledTree hs ranks d K z.ret node X fuel ∧ t.reg 13=.ptr node ∧ Present z.ret ∧
      134*z.time+fuel≤leftCash+rightCash+1506*z.time+56000*(l.weight+r.weight) := by
  let z := (BlockState.primary hs).join l r
  obtain ⟨b,node,Y,fuel,go,ext,top,active,assembled,due⟩ :=
    join_installed hs (Lift.window src_ H) left right dis one two balanced first second
  obtain ⟨t,k,g,K,next,run,post⟩ := Lift.translated join_growing go initial.ready initial.data
  have opened := Lift.opened_out go initial.ready join_growing
  have final_ := Lift.renamed_opened (a:=b) opened post.image
  have eq : t.reg ∘ Lift.reg=HeapFrame.row g b.reg := funext post.heap.ports
  have more := Lift.retained post.image ext initial.ready.1 post.held
  have lifted := assembled.rename post.image (fun _ h => post.held _ (one.family.controller h))

  refine ⟨t,k,K,next,g node,_,fuel,run.mono (by omega) (by omega),
    ⟨by rw [eq];exact final_,by rw [eq];exact post.heap⟩,post.retains,more,
    lifted.change ?_,?_,active,due⟩
  · intro q hq
    rw [show z.ret.lines=l.lines∪r.lines from (BlockState.primary hs).join_set _ _ dis] at hq
    exact (post.held _ ((Finset.mem_union.mp hq).elim
      (fun h => one.family.base h) (fun h => two.family.base h))).symm
  change t.reg (Lift.reg 13)=_
  rw [post.heap.ports 13,row_apply,top];rfl


end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Grove.Prepare.Operand.Index
