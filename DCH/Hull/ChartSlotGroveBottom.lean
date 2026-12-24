module

public import DCH.Hull.ChartSlotGroveActivate
import Mathlib.Tactic

/-! Execute the terminal pair selected by the physical traversal and preserve the registered return word on the same execution. -/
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

open SingletonEdit.Join (trace potential)

theorem Destination.run_pair (e : Destination hs ranks d p K)
    (ok : Descent.Ready s K mate m frame) (closed : Lift.Closed K) (arg : Called e s) :
    let price := 1092*e.report.length+2021
    ∃t k L next,trace.Runs s t price (s.size+8*e.report.length) ∧
      Descent.Ready t L next k frame ∧ Kept K m mate L k next ∧ Lift.Closed L ∧
      e.Complete s t L ∧ price+potential e.output=potential e.input+2021 := by
  let v := e.scene
  let pair := expand v.pair e.more
  have left := v.lhs.current.vertical
  have right := v.rhs.current.vertical
  have single := v.single e.terminal
  have solo := v.solo e.terminal
  obtain ⟨base,hdr,slot,prev⟩ := arg
  obtain ⟨t,k,L,next,run,ready,keep,alive,legal,out,cost,_⟩ :=
    SingletonEdit.Join.represented_runs pair v.children left right solo single v.other_side
      v.top v.px ok closed base hdr slot
  have saved := out.path.caller v.other_side v.children left right solo single
    v.top v.px ok closed base hdr slot
  have head := out.path.current v.other_side v.children left right single v.px
  exact ⟨t,k,L,next,run,ready,keep,alive,⟨⟨base,hdr,slot,prev⟩,legal,out,head,saved,
    (saved.2 8 (by decide)).trans prev⟩,cost⟩

def bottom : Descent.Program := .seq 0 (activate.code 0) trace

theorem bottom_runs (e : Destination hs ranks d p K)
    (ok : Descent.Ready s K mate m frame) (closed : Lift.Closed K)
    (here : Cursor s (d.base p) e.scene.x.addr e.back) :
    let price := 1092*e.report.length+2028
    ∃t k L next,bottom.Runs s t price (s.size+8*e.report.length) ∧
      Descent.Ready t L next k frame ∧ Kept K m mate L k next ∧ Lift.Closed L ∧
      Hands s t ∧ (∃a : Machine,a.heap=s.heap ∧ e.Complete a t L) ∧
      price+potential e.output=potential e.input+2028 := by
  obtain ⟨a,run,fixed,saved,ready,arg⟩ := activate_runs (e:=e) ok here
  obtain ⟨t,k,L,next,call,final_,kept,live,done_,budget⟩ := e.run_pair ready closed arg
  have full := Routine.seq_runs 0 run call
  have := run.output_size
  dsimp only
  refine ⟨t,k,L,next,full.mono (by omega) (by omega),final_,kept,live,?_,⟨a,fixed,done_⟩,by omega⟩
  intro i hi
  have prior : i∈([5,8,10,12,13,14,33,34,35,36] : List (Fin 37)) := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hi ⊢;tauto
  exact (done_.saved.2 i prior).trans (saved i hi)

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Grove
