module

public import DCH.Hull.ChartSlotGroveRenew
public import DCH.Hull.ChartSlotGroveStepCost
import Mathlib.Tactic

/-! Neither merger can clobber a coordinate pair. Both private edits and the two public splices therefore preserve the entire suspended stack. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Grove
open PointerMachine HeapFrame Parametric Kinetic Epoch.Group Group.Native
open Merger.Physical (Extends)
open Merger.Physical.SourceSplice (Thread)
open Outer (Block)
open scoped Classical
variable {σ : Type} {op : Merger.Operations σ}
  {rep : σ → Merger.Inputs → Merger.LocatorTable → Prop} {φ : σ → ℕ} {C : ℕ}
  {hs : Merger.Spec op rep φ C} {H J K L D : Rows 9} {i j k node child leaf root : ℕ}
  {d : JoinDelete.Physical.Directory} {v : Fin 9 → Word} {w : Word}
  {l r out : Block rep} {bs : List (Block rep)} {ranks pool : Finset ℕ}
  {A B X : List Merger.Physical.Cell} {S T : Finset Point}
  {q : Wire.Mounted H J d S T A B i j child leaf root}


open Wire (pair Mounted)
open Merger.Physical.SharedHandle.Alignment (locate)
open Merger.Physical (Cell)
variable {p : Point} {x y z : Merger.Physical.Cell} {n a : ℕ} {side : Bool}


open Merger.Physical.SourceSplice (setField set_keys set_read)
open Merger.Physical.BridgeCode (Script Atom ops assign)
open Descent (Machine Untouched marker Search)
open Lift (Kept)
variable {s t u : Machine} {m k frame : Rows 6} {mate : ℕ → ℕ}
  {base : ℕ}

open JoinDelete (inputsAt)
variable {e : Destination hs ranks d p K} {next : ℕ → ℕ}

open SingletonEdit.Join (potential)


open Merger.Physical.SourceSplice (firstWord headAddr ptr)
open JoinDelete.Physical
variable {v : Layer hs ranks d p H} {src dst : ExtractorMove.Mem} {back : Word}

open Merger.Physical (Base)
open Merger.Physical.SharedHandle (base_copy)
open Merger.Physical.SourceSplice (Chain.hasPayload base_not_shell)
open ForkPath.Borrowed.ArenaEdit (separated)

variable {bad : List Point}

theorem keeps_base (write : SingletonEdit.Patch.Installed H K node A B X x)
    (old : Thread H node (A++x::B)) (news : Merger.Physical.Chain H 1 X)
    (ok : Base H y) : Base K y := by
  have outside : y.base∉X.map Merger.Physical.Cell.addr := by
    intro hit
    obtain ⟨c,hc,eq⟩ := List.mem_map.mp hit
    exact base_not_shell ok (Chain.hasPayload news hc) eq.symm
  exact base_copy ok fun f _ => write.away _ (separated ok old) outside f

theorem Prepare.Step.coords (run : Prepare.Step v w src dst bad)
    (ok : Base src.heap y) : Base dst.heap y := by
  obtain ⟨u,X,Y,loc,name,A,B,E,F,K,done_,patch⟩ := run.records
  obtain ⟨t,b,lo,hi,first,same,last,_⟩ := done_.results
  have at_ : Base u.heap y := last.coords y (same.symm ▸ first.coords y ok)
  have lower := keeps_base patch.lower patch.input.first.chain patch.input.returned.low.chain at_
  obtain ⟨prior,after⟩ := patch.input.second_ready patch.lower
  exact keeps_base patch.upper prior.chain after.chain lower

theorem Prepare.Step.resume (run : Prepare.Step v w src dst bad)
    (path : Stack hs ranks d p src.heap K node x .nil S H v.root v.x w v.lines n) :
    Returning hs ranks d p K node x S n v.lines dst := by
  refine ⟨H,v.root,v.x,?_,run.window⟩
  rw [run.parent]
  exact path.renew (fun i live off => run.frame i live
    fun hit => off (v.pair.owned_live i hit)) fun _ => run.coords

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Grove
