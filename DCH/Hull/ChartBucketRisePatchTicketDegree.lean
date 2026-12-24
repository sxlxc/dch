module

public import DCH.Hull.ChartBucketRisePatchTicketFinish
public import DCH.Hull.ChartRankParameters
import Mathlib.Tactic

/-! Compute the journal editor's branching degree from the saved epoch header. Only a private twelve-register bank and the result lane are written. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Journal.Controller
open PointerMachine HeapFrame Parametric Kinetic IntervalTree Outer.Catalog
open scoped Classical

variable {σ : Type} {ops : Merger.Operations σ}
  {rep : σ → Merger.Inputs → Merger.LocatorTable → Prop} {φ : σ → ℕ} {C : ℕ}
  {hs : Merger.Spec ops rep φ C} {V : Type} {D : ℕ → ℕ} {hp : Parametric.Heap V D}
  {j K : ℕ} {X : Index hp} {mono : Monotone D} {P : Controller hs hp K}


open Buckets (Config Fleet Archive)
open Buckets.Renew
open Buckets.Renew.JournalAdapter (operand localStore Work Preserved duration multiplier)
open Buckets.Batch (atExtra)
open Slot.Primary.Lift
open Sentinels.Symbolic (Report)
open Sentinels.Symbolic.RecordKeys
open BucketMemory.Native.Historical (Preserves)
namespace Terminal

variable {a : State hs baseHeap j} {s t : Work 105} {h frame : Rows 6} {c : Config}
  {f : Fleet} {idx : Buckets.Epoch} {cs : List SCall} {cmd : SCall}
  {ids : List ℕ} {rs : List Sentinels.Symbolic.Report}

open BucketMemory.Native (roomPeak roomCost)
variable {l : ℕ}

variable {A : ArchiveRows} {k : Rows 6} {g : Fleet} {p : Point}
  {fb : Sentinels.Symbolic.RecordKeys.Row} {side : Word}


variable {d : Config} {base next q : Rows 6}

open Buckets (Routing)
open BucketMemory.Native.Historical (SideAt)

open Buckets.Seek.Up.Flat
open Buckets.PairPage (mask mask_lookup mask_keys)
variable {src dst : Buckets.Renew.Mem} {out : Buckets.Epoch}
  {e : Buckets.Batch.Extras} {M n fee : ℕ}
  {post : Config} {rep₀ : Sentinels.Symbolic.Report}

open Buckets.Renew.JournalAdapter (launch routed invoke invoke_runs)
open Buckets.Seek.Up.Flat.Feed (bootstrap work growth reserved)
local notation "navTime" => NavigationCompare.clock
local notation "keyTime" => PageKeyMachine.clock
variable {i : ℕ} {r : Driver.Row}

open Buckets.Seek.Up (Parent Layout)
variable {z : Parent} {tab : Layout} {cap : ℕ}

variable {B : ArchiveRows} {own rest : Rows 6}
open Buckets.First (retain recover extract)


namespace Mutable
open Buckets.Seek.Up.Flat.Rise.ChildEdit.Ancestor (Endpoint)
open Buckets.Renew.JournalAdapter.InPlace (degreeLane)
open Buckets.Renew.JournalAdapter.InPlace.Unified (Available Accepts command_runs)
variable {keep : BlockImage j → Prop} {N : ℕ}
local notation "IP" => Buckets.Seek.Up.Flat.Rise.ChildEdit.Ancestor.InPlacePort.Published
local notation "amount" => Buckets.Seek.Up.Flat.Rise.ChildEdit.Ancestor.InPlacePort.amount
local notation "capacity" => Buckets.Seek.Up.Flat.Rise.ChildEdit.Ancestor.InPlacePort.capacity


open Merger.Physical.BridgeCode (assign Script)
open Buckets.Renew.JournalAdapter (embed)

def counterReg (x : Fin 12) : Fin width := ⟨x.val,x.isLt.trans_le (by decide)⟩

def counter : Fin 12 ↪ Fin (9+(width+105)) :=
  ⟨fun x => embed 105 (counterReg x),
    fun _ _ eq => Fin.ext (congrArg (fun v : Fin width => v.val) ((embed 105).injective eq))⟩

theorem counter_safe (x : Fin 12) (y : Fin 7) : counter x ≠ slot (operand 105 y) := by
  intro eq
  have same := congrArg Fin.val ((embed 105).injective (show
    embed 105 (counterReg x)=embed 105 (high y) from eq))
  simp only [counterReg,high,Fin.val_natAdd] at same
  exact (x.isLt.trans_le ((show 12 ≤ _ by decide).trans (Nat.le_add_right ..))).ne same

def readLevel : Script (9+(width+105)) 6 := assign (.copy (slot wires.header.level) (counter 5))
def saveDegree : Script (9+(width+105)) 6 := assign (.copy (counter 6) (slot (degreeLane 105)))

def initEditor := Routine.seq (port 0) (readLevel.code (port 0))
  (.seq (port 0) (RegisterMap.program Blocks.parameters counter) (saveDegree.code (port 0)))

theorem degree_off (x : Fin 7) : operand 105 x ≠ degreeLane 105 :=
  fun eq => Rise.ChildEdit.Ancestor.InPlacePort.aux_lane x
    (Fin.ext (congrArg (fun v : Fin (width+105) => v.val) eq.symm))

set_option maxRecDepth 4096 in
theorem initEditor_runs (s : Work 105) (large : 256≤j)
    (level : Header.Level (s.extra wires.header.level) j) :
    ∃t,initEditor.Runs s t (48*(j+1)+4) s.size ∧ t.heap=s.heap ∧
      Preserved s t ∧ (∀i,t.extra (operand 105 i)=s.extra (operand 105 i)) ∧
      t.extra (degreeLane 105)=.scalar ((degree j:ℕ):ℝ) := by
  let u := s.put (counter 5) (s.extra wires.header.level)
  have first : readLevel.exec s=some u := rfl
  have input : Header.Level ((RegisterMap.gather counter u).reg 5) j := by
    change Header.Level (u.reg (counter 5)) j
    simpa [u,PointerMachine.Store.put] using level
  obtain ⟨dst,compute_,heap,vals,_⟩ :=
    Blocks.parameters_runs (RegisterMap.gather counter u) input large
  let v := RegisterMap.store counter u.reg dst
  have call := RegisterMap.runs Blocks.parameters counter u.reg compute_
  rw [RegisterMap.store_gather] at call
  let t := v.put (slot (degreeLane 105)) (v.reg (counter 6))
  have last : saveDegree.exec v=some t := rfl
  have full := Routine.seq_runs (port 0) (readLevel.sound (port 0) first).1
    (Routine.seq_runs (port 0) call (saveDegree.sound (port 0) last).1)
  have stable (i : Fin (9+(width+105))) (avoid : ∀x,counter x≠i) (out_ : i≠slot (degreeLane 105)) :
      t.reg i=s.reg i := by
    have untouched : v.reg i=u.reg i := RegisterMap.outside counter u.reg dst.reg avoid
    simp only [t,PointerMachine.Store.put,Function.update_of_ne out_,untouched]
    simp [u,PointerMachine.Store.put,Function.update_of_ne (avoid 5).symm]
  refine ⟨t,full.mono ?_ ?_,heap,⟨?_,?_⟩,?_,?_⟩
  · change 1+1+(48*(j+1)+1+1)≤_
    omega
  · have bound : v.size≤s.size := compute_.output_size
    change max s.size (max s.size v.size)≤s.size
    omega
  · exact fun _ => stable _ (fun _ => slot_ne _ _) (slot_ne _ _).symm
  · intro i
    exact stable _ (fun x => JournalAdapter.saved (counterReg x) i)
      (JournalAdapter.saved _ i).symm
  · intro i
    exact stable _ (fun x => counter_safe x i)
      (fun eq => degree_off i (Fin.ext (Nat.add_left_cancel (congrArg (fun v : Fin (9+(width+105)) => v.val) eq))))
  · have done : RegisterMap.gather counter v=dst := RegisterMap.gather_store _ _ _
    change t.reg (slot (degreeLane 105))=_
    rw [show t.reg (slot (degreeLane 105))=v.reg (counter 6) by simp [t,PointerMachine.Store.put]]
    change (RegisterMap.gather counter v).reg 6=_
    rw [done];exact vals.group

end Mutable
end Terminal
end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Journal.Controller
