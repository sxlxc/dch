module

public import DCH.Hull.ChartSlotPeelShelterMint
public import DCH.Hull.ChartSlotPeelMintPair
public import DCH.Hull.ChartSlotGroveLiftHandoff
public import DCH.Hull.ChartSlotGroveIndexSoloClosure
public import DCH.Hull.ChartSlotGrovePeerInitial
import Mathlib.Tactic

/-! Switch the stored heap directly from packed join to visible-deletion calls. -/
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
open SingletonEdit (small)
set_option maxRecDepth 4096 in
theorem linked_pair_runs (one : InstalledTree hs ranks d H l i A leftCash) (two : InstalledTree hs ranks d H r j B rightCash)
    (left : Present l) (right : Present r) (dis : Disjoint l.lines r.lines)
    (balanced : l.weight=r.weight)
    (ok : Descent.Ready src H mate m frame) (closed : Lift.Closed H)
    (lhs : src.reg 4=.ptr i) (rhs : src.reg 36=.ptr j) :

    let z := (BlockState.primary hs).join l r
    ∃u k J next node Y fuel,Peeling.Mint.pair.Runs src u (938*z.time+70) (src.size+6*z.time) ∧
      Descent.Ready u J next k frame ∧ Kept H m mate J k next ∧ Lift.Closed J ∧
      Extends H J ∧ Cleanup.Safe src u ∧ InstalledTree hs ranks d J z.ret node Y fuel ∧
      u.reg 4=.ptr node ∧ Present z.ret ∧
      134*z.time+fuel≤leftCash+rightCash+1506*z.time+56000*(l.weight+r.weight) := by
  have ev : Mint.stage.exec src=some (Mint.staged src) := rfl
  have init := (Mint.stage.sound 0 ev).1
  have initial : Lift.Start (small (Mint.staged src)) m frame H mate := by
    have no : Lift.Live H .nil := by intro _ eq;cases eq
    have here : Lift.Live H (src.reg 4) := by
      rw [lhs];intro z eq;cases Word.ptr.inj eq;exact read_live one.family.current.thread.forward.1
    have header : Lift.Live H (src.reg 36) := by
      rw [rhs];intro z eq;cases Word.ptr.inj eq;exact read_live two.family.current.thread.forward.1
    refine ⟨⟨closed,?_⟩,ok.heap,ok.dis,ok.release,ok.packed_,fun _ => rfl⟩
    intro i;fin_cases i <;> first | exact no | exact here | exact header
  obtain ⟨b,k,J,next,node,Y,fuel,run,post,kept,more,tree,top,present,due⟩ :=
    packed_join one two left right dis initial lhs rhs balanced
  let file := Store.extra (R:=18) (K:=19) (Mint.staged src)
  let u := b.extend file
  have bank := (Lift.program indexJoin).bank_runs file run
  unfold small file at bank
  rw [Store.extend_base] at bank

  have end_ : Mint.finish.exec u=some (Mint.finished u) := rfl
  have full_ := Routine.seq_runs 0 init (Routine.seq_runs 0 bank (Mint.finish.sound 0 end_).1)
  have time : Mint.stage.cost+Mint.finish.cost≤68 := by decide
  have le : u.size≤src.size+6*((BlockState.primary hs).join l r).time := run.output_size
  have bankSize : (Store.base (R:=18) (K:=19) (Mint.staged src)).size=src.size := rfl
  have same : (Mint.staged src).size=src.size := rfl
  refine ⟨Mint.finished u,k,J,next,node,Y,fuel,full_.mono (by omega) (by omega),
    ⟨post.data.union,post.data.disjoint,post.data.heap,post.data.release⟩,
    kept,post.ready.1,more,?_,tree,top,present,due⟩
  intro i hi
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
  rcases hi with rfl|rfl|rfl|rfl|rfl <;> rfl


end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Grove.Prepare.Operand.Index
