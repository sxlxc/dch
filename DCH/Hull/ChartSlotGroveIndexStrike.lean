module

public import DCH.Hull.ChartSlotGroveIndexDescent
import Mathlib.Tactic

/-! Feed the actual terminal pair through the bottom Replace and retain all weights and caller pointers. -/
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

theorem measured_strike (trail : Weighed hs ranks d p H node x (n+1) out)
    (ok : Descent.Ready src H mate m frame) (closed : Lift.Closed H)
    (arg : src.reg 0=.ptr (d.base p)) (slot : src.reg 2=.ptr x.addr) :
    ∃t k L next K,∃e : Destination hs ranks d p K,
      let price := 45*n+1092*e.report.length+2053
      strike.Runs src t price (src.size+8*e.report.length) ∧
      Descent.Ready t L next k frame ∧ Kept H m mate L k next ∧ Lift.Closed L ∧
      Replaced hs ranks d p H node x n src t L e out.lines ∧
      Spine hs ranks d p K H node x n H .nil e out ∧
      price+potential e.output=potential e.input+45*n+2053 := by
  obtain ⟨src₁,c₁,h₁,r₁,i₁⟩ := beginDown_runs ok arg slot
  obtain ⟨src₂,c₂,h₂,r₂,i₂,tag⟩ := inspect_runs trail.trail (Extends.refl H) r₁ i₁
  obtain ⟨u,z,K,e,c₃,h₃,ready,here,kept,links,safe,live,path⟩ :=
    descent trail (Extends.refl H) r₂ closed i₂ (by intro i eq;cases eq) tag
  have held := h₁.trans (h₂.trans h₃)
  have run : seek.Runs src u (45*n+24) src.size := by
    have one := c₁.output_size
    have two := c₂.output_size
    exact (Routine.seq_runs 0 c₁ (Routine.seq_runs 0 c₂ c₃)).mono (by omega) (by omega)
  obtain ⟨t,k,L,next,call,done_,more,alive,saved,⟨a,_,res⟩,budget⟩ :=
    bottom_runs e ready safe here
  have full := Routine.seq_runs 0 run call
  have := run.output_size
  refine ⟨t,k,L,next,K,e,full.mono (by omega) (by omega),done_,kept.trans more,alive,
    ⟨path.reached,links,safe,live,?_,res.back,⟨a,res⟩⟩,path,by omega⟩
  intro i hi
  apply (saved i hi).trans
  apply held
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
  omega

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Grove.Prepare.Operand.Index
