module

public import DCH.Hull.ChartSlotPeelShelterBill
public import DCH.Hull.ChartSlotPeelShelterNames
public import DCH.Hull.ChartSlotPeelShelterPrimary
public import DCH.Hull.ChartSlotGroveIndexTracked

public import DCH.Hull.ChartSlotGrovePortalLoop
import Mathlib.Tactic

/-! Execute the adaptive loop in the six-field arena with the real allocation and reserve costs. -/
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


open JoinDelete.ReplyPath (credit)
variable {funds held leftCash rightCash reserve before after : ℕ}

open Upward (live checked guard flag_runs reports)
open PointerMachine.RecordFields
open Lift (Kept)
open JoinDelete.ReplyPath (balance remaining)
variable {bank debt : ℕ} {rebuilt : Prop}

theorem Returning.current (start : Returning hs ranks d p H node x out n s Sound T bank rebuilt funds debt) :
    Current hs ranks d p H node x out.lines n T s := by
  obtain ⟨J,i,z,l,_,_,path,rfl,win,keep,_⟩ := start.up
  exact ⟨J,i,z,path.track.route,win,keep⟩

structure CompletedAscent (hs : Merger.Spec op rep φ C) (ranks : Finset ℕ)
    (d : JoinDelete.Physical.Directory) (p : Point) (out : Block rep) (H : Rows 9)
    (node n : ℕ) (T : Finset Point) (src : ExtractorMove.Mem) (J : Rows 9)
    (xs : List (Finset Point)) (work bank : ℕ) (rebuilt : Prop) (funds debt : ℕ) : Prop where
  trace : ∃dst,ascend.Runs src dst (7+work) dst.size ∧
    Ascent hs ranks d p H out.lines n T src dst xs work bank ∧
    Landed hs ranks d p out node dst (n>0 ∨ rebuilt) funds (debt+28000*(reports p xs+n)+7*bank) ∧
    ∃g : Names,Embeds g ∅ dst.heap J ∧ ∀i∈src.heap.keys,g i=i

variable {src : Lift.Host 16} {m frame : Rows 6} {mate : ℕ → ℕ}

theorem packed_ascend (ok : Protection hs ranks d p Sound) (initial : Lift.Start src m frame L mate)
    (start : Returning hs ranks d p H node x out n (Lift.window src L) Sound T bank rebuilt funds debt)
    (tree : Family hs ranks ∅ d H out node X) (hit : p∈out.lines) (keys : H.keys⊆L.keys) :
    ∃b k J next xs work,(Lift.program ascend).Runs src b (7*(7+work)) b.size ∧
      Lift.Start b k frame J next ∧ Kept L m mate J k next ∧
      Window d p out.lines node (Lift.window b J) ∧ b.reg 8=.nil ∧
      b.size+6*(packet out.lines p).length=src.size+6*(packet T p).length+14*reports p xs ∧
      CompletedAscent hs ranks d p out H node n T (Lift.window src L) J xs work bank rebuilt funds debt ∧
      (∃Y fuel,InstalledTree hs ranks d J ((BlockState.primary hs).erase out p).ret node Y fuel ∧
        fuel+(debt+28000*(reports p xs+n)+7*bank)≤funds) ∧
      7*(7+work)+7000*remaining p xs+14000*(packet out.lines p).length+2240*T.card+7700*n ≤
        7000*balance xs+14000*(packet T p).length+2240*out.lines.card+7*bank+56 := by
  obtain ⟨dst,xs,work,go,path,landed,change_,bill⟩ := ascend_runs ok start
  obtain ⟨b,k,g,J,next,run,post⟩ := Lift.translated ascend_growing go initial.ready initial.data
  have opened := Lift.opened_out go initial.ready ascend_growing
  have final_ := Lift.renamed_opened (a:=dst) opened post.image
  have eq : b.reg ∘ Lift.reg=HeapFrame.row g dst.reg := funext post.heap.ports
  have le := go.input_size
  have size := post.size
  obtain ⟨zero,win,fuel,⟨A,root⟩,_,due⟩ := id landed
  refine ⟨b,k,J,next,xs,work,run.mono le_rfl (by omega),
    ⟨by rw [eq];exact final_,by rw [eq];exact post.heap⟩,post.retains,
    Upward.rename win post.image post.held start.current.ordinary eq,?_,by omega,
    ⟨dst,go,path,landed,g,post.image,post.held⟩,?_,by omega⟩
  · change b.reg (Lift.reg 8)=_
    rw [post.heap.ports,HeapFrame.row_apply,zero];rfl
  have held (i) (hi : i∈H.keys) := post.held i (keys hi)
  have now := root.rename post.image (fun i hi => held i (tree.controller hi))
  rw [held node (read_live tree.current.thread.forward.1)] at now
  refine ⟨_,fuel,now.change ?_,due⟩
  intro x hx
  rw [show ((BlockState.primary hs).erase out p).ret.lines=out.lines.erase p from
    (BlockState.eraseCall hs out p).property.set_eq hit] at hx
  exact (held _ (tree.base (Finset.mem_erase.mp hx).2)).symm

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Grove.Prepare.Operand.Index
