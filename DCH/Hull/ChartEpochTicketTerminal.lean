module

public import DCH.Hull.ChartEpochTicketRepeat
public import DCH.Hull.ChartBucketRenewCommand
import Mathlib.Tactic

/-! A fixed register layout for resident deletions and publications. Both handlers use the same driver and preserve the primary and ticket registers. -/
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

variable {A : ArchiveRows}
variable {a : State hs baseHeap j} {s t : Work 105} {h frame : Rows 6} {c : Config}
  {f : Fleet} {idx : Buckets.Epoch} {cs : List SCall} {cmd : SCall}
  {ids : List ℕ} {rs : List Sentinels.Symbolic.Report}

def layout : Fin (39+66) ↪ Fin (width+105) :=
  ⟨Fin.natAdd width,fun _ _ eq => Fin.ext (Nat.add_left_cancel (congrArg Fin.val eq))⟩

def wires := Bank.wiring (Scratch.io layout)
def bank : Bank wires := Bank.build (Scratch.io layout)
def temp : Scratch bank := Scratch.circuit layout
def cursor : Fin 105 := Fin.natAdd 39 (Fin.castAdd 27 (19 : Fin 39))
def machine := JournalAdapter.driver cursor temp.remove

theorem circuit : machine=temp.driver (JournalAdapter.program 105) := rfl
theorem pointer : machine.cursor=bank.saved 19 := rfl

theorem kept (ok : Preserved s t) : bank.Kept s t :=
  ⟨fun i => ok.caller (Fin.natAdd 39 (Fin.castAdd 27 i)),
    fun i => ok.caller (Fin.natAdd 39 (⟨39+i.val,by omega⟩ : Fin 66)),
    ok.caller (Fin.natAdd 39 (63 : Fin 66)),ok.caller (Fin.natAdd 39 (64 : Fin 66))⟩

structure Prepared (a : State hs baseHeap j) (idx : Buckets.Epoch) (cs : List SCall)
    (s : Work 105) (h : Rows 6) (c : Config) (f : Fleet) (A : ArchiveRows := {})
    (keep : BlockImage j → Prop := fun _ => True) : Prop where
  registry : Registered bank a idx cs ⟨s.extra,h⟩ c f A keep
  root : s.extra (operand 105 1)=c.root
  data : ∃q fb,A.fallback=some fb ∧ Archive c h f idx q fb ∧
    Buckets.Stream.Stable c h f idx fb (s.extra (operand 105 2)) ∧
    ReadyQueue c q fb (s.extra machine.cursor) cs

theorem Prepared.empty {keep : BlockImage j → Prop} (old : Prepared a idx [] s h c f A keep) :
    s.extra machine.cursor=.nil := by rw [pointer];exact old.registry.stop

theorem Prepared.start {keep : BlockImage j → Prop} (old : Prepared a idx (cmd::cs) s h c f A keep) :
    ∃i r q fb,s.extra machine.cursor=.ptr i ∧ h.lookup i=some r ∧ A.fallback=some fb ∧ Archive c h f idx q fb ∧
      Buckets.Stream.Stable c h f idx fb (s.extra (operand 105 2)) ∧
      CommandArgs c q fb r cmd ∧ ReadyQueue c q fb (r 0) cs ∧
      Registered bank a idx cs ⟨(machine.loaded s i r).extra,h⟩ c f A keep := by
  obtain ⟨q,fb,cut,archive,ready,i,r,ptr,rd,args,tail⟩ := old.data
  have read := archive.reads _ _ rd
  exact ⟨i,r,q,fb,ptr,read,cut,archive,ready,args,tail,(old.registry.shift pointer ptr read).1⟩

end Terminal

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Journal.Controller
