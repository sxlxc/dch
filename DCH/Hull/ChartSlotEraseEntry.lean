module

public import DCH.Hull.ChartSlotEraseCommand
import Mathlib.Tactic

/-! An exact hidden delete runs on the same desk as insertion. It preserves the rank and point records and publishes a single external retirement. -/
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

open IntervalTree
open BucketMemory.Native.Historical (Preserves)
open Buckets (Config)
variable {c : Config} {p : Point} {v : Tagged hs hp j} {s : Desk}
  {archive : Rows 6}

theorem Waiting.release (wait : Waiting v d db ids (handles (ports s)) m w H mate) :
    Release w (s.reg 25) := by
  obtain ⟨x,eq,ok⟩ := wait
  rw [← show x.reg 25=s.reg 25 from congrFun eq 5]
  exact ok.start.data.release

theorem Paired.active (card : Paired c H w mate d p) : c.line (c.tag p) := by
  obtain ⟨_,_,_,_,_,a,_⟩ := card
  exact a.active

theorem erased_live (v : Tagged hs hp j) (p : Point) (big live) :
    (v.erase p big live).ret.data.live=v.data.live.erase p := by
  let k := checkedRun (v.data.hit p) (v.data.LiveHit p) (v.data.actual_hit p live)
  let z := v.data.frame.erase k.ret.1.1 k.ret.1.2 k.ret.2.1 k.ret.2.2.1 big Rebuild.logBudget_mono
  exact z.geometry.trans (congrArg v.data.live.erase k.ret.2.2.2)

def eraseAndPublish (seen : Code37) := eraseEntry retireTicket seen

theorem eraseAndPublish_hidden (seen : Code37) (v : Tagged hs hp j) (p : Point) (big live)
    (s : Desk) (wait : Waiting v d db ids (handles (ports s)) m w H mate)
    (eq : s.heap=w ∪ frame) (dis : w.Disjoint frame)
    (cards : ∀q∈v.data.live,Paired c H w mate d q)
    (stored : Registry.Native.At c.registry c.extra archive v.data.idx.db.links)
    (reads : Preserves archive s.heap) (fb : Fallback)
    (arg : s.reg 33=incidence c p) (tag : c.tag=v.book.tag)
    (miss : ¬ Visible v p live) :
    let b := (v.erase p big live).ret
    let job := Journal.emitErase v p big live
    ∃t k,(eraseAndPublish seen).Runs s t 41 (s.size+1) ∧
      Waiting b d db ids (handles (ports t)) m k H mate ∧ t.heap=k ∪ frame ∧ k.Disjoint frame ∧
      Preserves w k ∧ t.reg 35=s.reg 35 ∧ t.reg 36=s.reg 36 ∧
      (∀q∈b.data.live,Paired c H k mate d q) ∧ ReadyQueue c k fb (t.reg 19) job.journal.ret := by
  let a := unpacked s (ownerAt c v p)
  have active := (cards _ live).active
  obtain ⟨t,k,run,union,apart,ext,rel,same,top,bot,queue⟩ :=
    retireTicket_runs a c fb p eq dis wait.release arg active
  have full := eraseEntry_runs v p live s stored reads arg active (congrFun tag p)
    retireTicket seen (t:=t) (time:=33) (peak:=s.size+1) (by rw [ite_eq_right miss];exact run)
  have stable : handles (ports a)=handles (ports s) := by funext i;fin_cases i <;> rfl
  rw [stable] at same
  refine ⟨t,k,full.mono le_rfl (max_le (Nat.le_add_right ..) le_rfl),
    same.symm ▸ (wait.hidden p big live miss).more ext rel,union,apart,ext,top,bot,?_,?_⟩
  · intro q hq
    rw [erased_live] at hq
    exact (cards _ (Finset.mem_erase.mp hq).2).more ext
  · rw [hidden_journal _ _ _ _ miss]
    rw [tag] at queue
    exact queue

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Lift
