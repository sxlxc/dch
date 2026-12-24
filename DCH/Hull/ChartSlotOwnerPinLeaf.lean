module

public import DCH.Hull.ChartSlotOwnerPinChecked
import Mathlib.Tactic

/-! The complete rank-zero branch commits its empty block and the exact two-element journal, preserving point handles and the epoch boundary records. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Lift
open PointerMachine HeapFrame Parametric Kinetic Epoch.Group Group.Native
open Merger.Physical (Extends)
open Outer (Block)
open Kinetic.Tournament
open Arena (front)
open scoped Classical

variable {σ : Type} {op : Merger.Operations σ}
  {rep : σ → Merger.Inputs → Merger.LocatorTable → Prop} {φ : σ → ℕ} {C : ℕ}
  {hs : Merger.Spec op rep φ C} {d : JoinDelete.Physical.Directory}
  {m w frame : Rows 6} {h j a : ℕ} {tab : Slot.Table h} {ids : List ℕ} {rs : List (Route h)}
  {cache : Cache (Block rep) h} {seed : Block rep} {event : Outer.Birth rep}
  {H : Rows 9} {mate : ℕ → ℕ} {events : List (Outer.Birth rep)} {js : List ℕ}
  {out : Block rep}


open Outer Catalog
variable {V : Type} {D : ℕ → ℕ} {hp : VerticalHeap V D} {db : Slot.Table (epochHeight j)}

namespace Owner
open IntervalTree
open Merger.Physical.BridgeCode (Script Atom ops assign)
open Buckets (Config)
variable {c : Config} {p : Point} {v : Tagged hs hp j} {s : Desk}
  {g : Point → ℕ} {book next after : Rows 6} {slot : Word} {ps : List Point}

open IntervalTree.BucketMemory.Native.Historical (Preserves)

variable {fb : Fallback} {t : Desk}

set_option maxRecDepth 4096 in
theorem leafPinned_safe (v : Tagged hs hp j) (p : Point) (big live) (s : Desk)
    (ok : Lift.Layout c v d db ids s m w H mate (some fb))
    (pins : Pins v db g book m H d)
    (eq : s.heap=w ∪ frame) (dis : w.Disjoint frame)
    (ptr : s.reg 8=.ptr (db.addr (Slot.target v p live)))
    (arg : s.reg 33=incidence c p) (tag : c.tag=v.book.tag)
    (bottom : rankZero v p live) :
    let b := (v.erase p big live).ret
    let job := Journal.emitErase v p big live
    ∃t k z K mate',leaf.Runs s t 119 (s.size+5) ∧ t.heap=z ∪ frame ∧ z.Disjoint frame ∧
      Lift.Layout c b d db ids t k z K mate' (some fb) ∧ Spared H w mate K z mate' ∧
      (∃J,Extends H J ∧ Shield J K) ∧ ReadyQueue c z fb (t.reg 19) job.journal.ret ∧ Pins b db g book k K d := by
  obtain ⟨u,k,y,K,mate',step_,split_,sep,wait,named,held,safe,loc,same⟩ :=
    clearPinned_safe v p big live s ok.ranks pins eq dis ptr bottom
  obtain ⟨t,z,run,heap,apart,ext,rel,regs,top,bot,queue⟩ :=
    leafPackets_runs u split_ sep wait.release ((same 33 (by decide)).trans arg)
      (ok.points _ live).active fb
  obtain ⟨h,fixed,cuts⟩ := ok.cuts
  have protected_ : Spared H w mate K z mate' := Spared.more ⟨held.spare⟩ ext
  have cap := step_.output_size
  refine ⟨t,k,z,K,mate',(Routine.seq_runs 0 step_ run).mono le_rfl (by omega),
    heap,apart,⟨regs.symm ▸ wait.more ext rel,
      ⟨h,fixed.kept protected_,cuts.change (top.trans (same 35 (by decide)))
        (bot.trans (same 36 (by decide)))⟩,?_⟩,protected_,safe,?_,named⟩
  · intro q hq
    rw [erased_live] at hq
    have old := ok.points _ (Finset.mem_erase.mp hq).2
    exact (old.grow held (loc _ old.1) rfl).more ext
  · rw [bottom_journal _ _ _ _ bottom]
    rw [tag] at queue;exact queue

set_option maxRecDepth 4096 in
theorem leafPinned_runs (v : Tagged hs hp j) (p : Point) (big live) (s : Desk)
    (ok : Lift.Layout c v d db ids s m w H mate (some fb))
    (pins : Pins v db g book m H d)
    (eq : s.heap=w ∪ frame) (dis : w.Disjoint frame)
    (ptr : s.reg 8=.ptr (db.addr (Slot.target v p live)))
    (arg : s.reg 33=incidence c p) (tag : c.tag=v.book.tag)
    (bottom : rankZero v p live) :
    let b := (v.erase p big live).ret
    let job := Journal.emitErase v p big live
    ∃t k z K mate',leaf.Runs s t 119 (s.size+5) ∧ t.heap=z ∪ frame ∧ z.Disjoint frame ∧
      Lift.Layout c b d db ids t k z K mate' (some fb) ∧ Spared H w mate K z mate' ∧
      ReadyQueue c z fb (t.reg 19) job.journal.ret ∧ Pins b db g book k K d := by
  obtain ⟨t,k,z,K,mate',run,heap,free,done_,keep,_,queue,pos⟩ :=
    leafPinned_safe v p big live s ok pins eq dis ptr arg tag bottom
  exact ⟨t,k,z,K,mate',run,heap,free,done_,keep,queue,pos⟩

end Owner
end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Lift
