module

public import DCH.Hull.ChartSlotGroveIndexLoop
import Mathlib.Tactic

/-! Pack indexed returns into the six-field layout and pay for both input anchor insertion and report wiring from the same level credit. -/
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

namespace Prepare.Operand.Index
open Upward (flag flag_runs live checked guard activation reports)
open PointerMachine.RecordFields
open JoinDelete.ReplyPath (Pending volume remaining balance credit reply)
variable {bad : List Point} {work : ℕ} {mid : ExtractorMove.Mem} {xs : List (Finset Point)}

theorem Climbed.path (run : Climbed hs ranks d p H node x S n T src dst xs work) :
    xs.length=n ∧ T⊆S ∧ (∀U∈xs,p∈UpperChain U ∧ U⊆S) := by
  induction run with
  | done => exact ⟨rfl,Finset.Subset.refl _,by simp⟩
  | more v _ _ ih =>
    have sub : v.chosen.lines⊆v.lines := by rw [←v.sides];exact Finset.subset_union_left
    refine ⟨congrArg Nat.succ ih.1,sub.trans ih.2.1,?_⟩
    intro U mem
    rcases List.mem_cons.mp mem with rfl|hit
    · exact ⟨v.hit,ih.2.1⟩
    exact ih.2.2 U hit

theorem Climbed.space (run : Climbed hs ranks d p H node x S n T src dst xs work) :
    dst.size+3*(packet S p).length=src.size+3*(packet T p).length+7*reports p xs := by
  induction run with
  | done => simp [reports,checked,Store.size,Store.put]
  | @more n i a b c bad J ys v turn _ ih =>
    have eq := turn.choose_spec.size
    change b.size=a.size+_+_ at eq
    change _=a.size+_+7*((packet v.lines p).length+reports p ys)
    omega

theorem Climbed.credits (run : Climbed hs ranks d p H node x S n T src dst xs work) :
    remaining p xs+4*(reports p xs+n)=balance xs := by
  induction run with
  | done => rfl
  | @more n _ _ _ _ _ _ ys v _ _ ih =>
    have paid : credit (v.lines.erase p)+4*((packet v.lines p).length+1)=credit v.lines :=
      JoinDelete.ReplyPath.release v.hit
    change credit (v.lines.erase p)+remaining p ys+
      4*((packet v.lines p).length+reports p ys+(n+1))=credit v.lines+balance ys
    omega

theorem Climbed.bill (run : Climbed hs ranks d p H node x S n T src dst xs work) :
    work+2000*(packet S p).length+320*T.card+1100*n ≤
      2000*(packet T p).length+320*S.card+4000*(reports p xs+n)+72*activation xs+1 := by
  induction run with
  | done => simp [reports,activation];omega
  | @more n k a b c bad J ys v turn _ ih =>
    obtain ⟨_,step_⟩ := turn
    have bound := (Layer.skipped step_.receipt).2.2
    change charge v bad+9+k+_+_+1100*(n+1)≤
      _+_+4000*((packet v.lines p).length+reports p ys+(n+1))+
        72*((UpperChain v.lines).length+activation ys)+1
    rw [charge,Prepare.stepCost_exact]
    omega

theorem Climbed.paid (run : Climbed hs ranks d p H node x S n T src dst xs work) :
    (7+work)+1000*remaining p xs+2000*(packet S p).length+320*T.card+1100*n ≤
      1000*balance xs+2000*(packet T p).length+320*S.card+72*activation xs+8 := by
  have cost := run.bill
  have level := run.credits
  omega

variable {a b : Lift.Host 16}

/-- The witness contains the actual loop on nine-field rows and the
renaming into the final packed heap. -/
structure Exit (hs : Merger.Spec op rep φ C) (ranks : Finset ℕ)
    (d : JoinDelete.Physical.Directory) (p : Point) (H : Rows 9)
    (node : ℕ) (x : Merger.Physical.Cell) (S : Finset Point) (n : ℕ)
    (T : Finset Point) (src : ExtractorMove.Mem) (J : Rows 9)
    (xs : List (Finset Point)) (work : ℕ) : Prop where
  trace : ∃dst,finish.Runs src dst (7+work) dst.size ∧
    Climbed hs ranks d p H node x S n T src dst xs work ∧
    ∃g : Names,Embeds g ∅ dst.heap J ∧ ∀i∈src.heap.keys,g i=i

theorem packed (initial : Lift.Start a m frame L mate)
    (cur : Current hs ranks d p H node x S n T (Lift.window a L)) :
    ∃b k J next xs work,(Lift.program finish).Runs a b (7*(7+work)) b.size ∧
      Lift.Start b k frame J next ∧ Kept L m mate J k next ∧
      Window d p S node (Lift.window b J) ∧ b.reg 8=.nil ∧
      b.size+6*(packet S p).length=a.size+6*(packet T p).length+14*reports p xs ∧
      Exit hs ranks d p H node x S n T (Lift.window a L) J xs work := by
  obtain ⟨dst,xs,work,go,path⟩ := full cur
  obtain ⟨b,k,g,J,next,run,post⟩ := Lift.translated finish_growing go initial.ready initial.data
  have opened := Lift.opened_out go initial.ready finish_growing
  have final_ := Lift.renamed_opened (a:=dst) opened post.image
  have eq : b.reg ∘ Lift.reg=HeapFrame.row g dst.reg := funext post.heap.ports
  have le := go.input_size
  have size := post.size
  have change_ := path.space
  obtain ⟨zero,win⟩ := path.output
  refine ⟨b,k,J,next,xs,work,run.mono le_rfl (by omega),
    ⟨by rw [eq];exact final_,by rw [eq];exact post.heap⟩,post.retains,
    Upward.rename win post.image post.held cur.ordinary eq,?_,by omega,⟨dst,go,path,g,post.image,post.held⟩⟩
  change b.reg (Lift.reg 8)=_
  rw [post.heap.ports,HeapFrame.row_apply,zero];rfl

theorem Exit.live (sent : Exit hs ranks d p H node x S n T src J xs work) :
    ∃dst,Climbed hs ranks d p H node x S n T src dst xs work := by
  obtain ⟨dst,_,path,_⟩ := sent.trace
  exact ⟨_,path⟩

end Prepare.Operand.Index

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Grove
