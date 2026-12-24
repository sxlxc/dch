module

public import DCH.Hull.ChartSlotGroveLiftBank
import Mathlib.Tactic

/-! One fixed packed routine descends from a visible root occurrence, deletes it at the chosen leaf, then repairs every suspended pair. The same execution yields the root report and the path potential inequality. -/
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

namespace Upward
open PointerMachine.RecordFields
open JoinDelete.ReplyPath (Pending volume remaining balance credit reply)
variable {bad : List Point} {work : ℕ} {mid : ExtractorMove.Mem} {xs : List (Finset Point)}

def roundTrip : Descent.Program := .seq 0 strike program

/-- This amount covers activating the cold chains and visiting disjoint
siblings along one descent. -/
def prepaid (S : Finset Point) (xs : List (Finset Point)) :=
  7000*balance xs+2240*S.card+504*activation xs

def price (n : ℕ) (T : Finset Point) (p : Point) (work : ℕ) :=
  45*n+1092*(packet T p).length+2153+7*work

structure Journey (hs : Merger.Spec op rep φ C) (ranks : Finset ℕ)
    (d : JoinDelete.Physical.Directory) (p : Point) (H : Rows 9)
    (node : ℕ) (x : Merger.Physical.Cell) (S : Finset Point) (n : ℕ)
    (s u : Machine) (J : Rows 9) (xs : List (Finset Point)) (time : ℕ) : Prop where
  path : ∃t L K,∃e : Destination hs ranks d p K,∃ys work,
    Replaced hs ranks d p H node x n s t L e S ∧
    Exit hs ranks d p H node x S n e.scene.lines (caller t L) J ys work ∧
    xs=e.scene.lines::ys ∧ time=price n e.scene.lines p work
  output : Window d p S node (Upward.output u J)
  clear : u.reg 8=.nil
  saved : Hands s u
  peak : u.size≤s.size+14*reports p xs

theorem Journey.bound (out : Journey hs ranks d p H node x S n s u J xs work) :
    xs.length=n+1 ∧ (∀U∈xs,p∈UpperChain U ∧ U⊆S) ∧
    work+7000*remaining p xs+14000*(packet S p).length ≤ prepaid S xs := by
  obtain ⟨t,L,K,e,ys,cost,_,sent,rfl,rfl⟩ := out.path
  obtain ⟨_,trace⟩ := sent.live
  obtain ⟨len,sub,also⟩ := trace.path
  refine ⟨congrArg Nat.succ len,?_,?_⟩
  · intro U h
    rcases List.mem_cons.mp h with rfl|mem
    · exact ⟨e.scene.hit,sub⟩
    exact also U mem
  · have paid := trace.paid
    have drop : credit (e.scene.lines.erase p)+4*((packet e.scene.lines p).length+1)=credit e.scene.lines :=
      JoinDelete.ReplyPath.release e.scene.hit
    change price _ _ _ _+7000*(credit (e.scene.lines.erase p)+remaining p ys)+_ ≤
      7000*(credit e.scene.lines+balance ys)+2240*S.card+
        504*((UpperChain e.scene.lines).length+activation ys)
    unfold price
    omega

theorem roundTrip_runs (trail : Trail hs ranks d p H node x (n+1) S)
    (ok : Descent.Ready s H mate m frame) (closed : Lift.Closed H)
    (arg : s.reg 0=.ptr (d.base p)) (slot : s.reg 2=.ptr x.addr) :
    ∃u k J next xs time,roundTrip.Runs s u time (s.size+14*reports p xs) ∧
      Descent.Ready u J next k frame ∧ Kept H m mate J k next ∧ Lift.Closed J ∧
      Journey hs ranks d p H node x S n s u J xs time := by
  obtain ⟨t,a,L,b,K,e,go,ready_,held,alive,res,_⟩ := strike_runs trail ok closed arg slot
  obtain ⟨u,k,J,next,ys,work,back,final_,kept,safe,win,nil_,same,space_,end_⟩ :=
    program_runs res ready_ alive
  have cap := go.output_size
  rw [e.reply] at cap space_ go
  have budget : max (s.size+8*(packet e.scene.lines p).length) u.size ≤
      s.size+14*reports p (e.scene.lines::ys) := by
    change _≤s.size+14*((packet e.scene.lines p).length+reports p ys)
    omega
  refine ⟨u,k,J,next,e.scene.lines::ys,price n e.scene.lines p work,
    (Routine.seq_runs 0 go back).mono (by unfold price;omega) budget,final_,held.trans kept,safe,
    ⟨t,L,K,e,ys,work,res,end_,rfl,rfl⟩,win,nil_,?_,le_trans (le_max_right ..) budget⟩
  exact fun i hi => (same i hi).trans (res.saved i hi)

end Upward

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Grove
