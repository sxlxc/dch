module

public import DCH.Hull.ChartSlotGroveBottom
import Mathlib.Tactic

/-! One packed program from an active visible occurrence down any number of promoted pairs through both bottom Replace calls. -/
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

def strike : Descent.Program := .seq 0 seek bottom

structure Replaced (hs : Merger.Spec op rep φ C) (ranks : Finset ℕ)
    (d : JoinDelete.Physical.Directory) (p : Point) (H : Rows 9) (node : ℕ)
    (x : Merger.Physical.Cell) (n : ℕ) (s t : Machine) (L : Rows 9)
    (e : Destination hs ranks d p K) (S : Finset Point) : Prop where
  trace : Reached hs ranks d p K H node x n H .nil e S
  links : Backlinks H K (2*n+3)
  closed : Lift.Closed K
  live : Lift.Live K e.back
  saved : Hands s t
  parent : t.reg 8=e.back
  run : ∃a,e.Complete a t L

theorem strike_runs (trail : Trail hs ranks d p H node x (n+1) S)
    (ok : Descent.Ready s H mate m frame) (closed : Lift.Closed H)
    (arg : s.reg 0=.ptr (d.base p)) (slot : s.reg 2=.ptr x.addr) :
    ∃t k L next K,∃e : Destination hs ranks d p K,
      let price := 45*n+1092*e.report.length+2053
      strike.Runs s t price (s.size+8*e.report.length) ∧
      Descent.Ready t L next k frame ∧ Kept H m mate L k next ∧ Lift.Closed L ∧
      Replaced hs ranks d p H node x n s t L e S ∧
      price+potential e.output=potential e.input+45*n+2053 := by
  obtain ⟨u,z,K,e,run,held,ready,here,kept,links,safe,live,path⟩ := seek_runs trail ok closed arg slot
  obtain ⟨t,k,L,next,call,done_,more,alive,saved,⟨a,_,res⟩,budget⟩ :=
    bottom_runs e ready safe here
  have full := Routine.seq_runs 0 run call
  have := run.output_size
  refine ⟨t,k,L,next,K,e,full.mono (by omega) (by omega),done_,kept.trans more,alive,
    ⟨path,links,safe,live,?_,res.back,⟨a,res⟩⟩,by omega⟩
  intro i hi
  apply (saved i hi).trans
  apply held
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
  omega

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Grove
