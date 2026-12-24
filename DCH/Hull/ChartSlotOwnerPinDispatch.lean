module

public import DCH.Hull.ChartSlotOwnerPinLeaf
import Mathlib.Tactic

/-! Concrete visible-delete dispatch. A non-bottom result carries an actual occurrence, its selected tree, and the checked traversal and cost of that same tagged deletion. -/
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
variable {fb : Fallback} {archive : Rows 6} {t : Desk}

structure Positive (v : Tagged hs hp j) (p : Point) (big : 256≤j) (live : p∈v.data.live)
    (db : Slot.Table (epochHeight j)) (m : Rows 6) (H : Rows 9)
    (d : JoinDelete.Physical.Directory) (s : Desk) : Prop where
  seen : Visible v p live
  higher : ¬rankZero v p live
  entered : Entered v p live db m H d s
  checked : ∃a b r,Traversed v p big live a b r

def dispatchPinned := remove (openOccurrence.code 0)

/-- A simple deletion never enters the higher-rank continuation. For the entry
theorem alone, the continuation reads the occurrence and the child root. -/
def Allows (high : Routine 37 6) (v : Tagged hs hp j) (p : Point) (live : p∈v.data.live) :=
  Visible v p live → rankZero v p live ∨ high=openOccurrence.code 0

set_option maxRecDepth 4096 in
theorem dispatchChoice_runs (v : Tagged hs hp j) (p : Point) (big live)
    (high : Routine 37 6) (permitted : Allows high v p live)
    (s : Desk) (ok : Lift.Layout c v d db ids s m w H mate (some fb))
    (eq : s.heap=w ∪ (book ∪ frame)) (dis : w.Disjoint (book ∪ frame))
    (apart : book.Disjoint frame) (old : Pins v db g book m H d) (origin : Origin c g frame p)
    (stored : Registry.Native.At c.registry c.extra archive v.data.idx.db.links)
    (reads : Preserves archive s.heap)
    (arg : s.reg 33=incidence c p) (tag : c.tag=v.book.tag) :
    let b := (v.erase p big live).ret
    let job := Journal.emitErase v p big live
    ∃t, (remove high).Runs s t (8*j+143) (s.size+5) ∧
      ((∃k z K mate', Lift.Layout c b d db ids t k z K mate' (some fb) ∧
         t.heap=z ∪ (book ∪ frame) ∧ z.Disjoint (book ∪ frame) ∧
         Spared H w mate K z mate' ∧ ReadyQueue c z fb (t.reg 19) job.journal.ret ∧
         Pins b db g book k K d ∧ (Visible v p live → rankZero v p live)) ∨
       (Positive v p big live db m H d t ∧ Lift.Layout c v d db ids t m w H mate (some fb) ∧
         t.heap=s.heap ∧ t.reg 33=incidence c p)) := by
  obtain ⟨_,_,state⟩ := ok.ranks
  by_cases seen : Visible v p live
  · let u := unpacked s (ownerAt c v p)
    have prior : Lift.Layout c v d db ids u m w H mate (some fb) := marked_layout ok
    have lay : Layout book w frame u := Layout.opened eq dis apart
    obtain ⟨x,run,hold,ptr,test_⟩ := probe_runs v p live big u prior.ranks lay (old.position state)
      origin arg seen
    have size : x.size=s.size := congrArg (fun h : Rows 6 => h.keys.card) hold.heap
    have handle : x.reg 33=incidence c p := (hold.same 33 (by decide) (by decide)).trans arg
    have finish {t : Desk} {time peak : ℕ}
        (entry : (Routine.branch atZero leaf high).Runs x t time peak)
        (small : time≤120) (space : peak≤x.size+5) :
        (remove high).Runs s t (8*j+143) (s.size+5) := by
      have code := Routine.seq_runs 0 run entry
      have full := eraseEntry_runs v p live s stored reads arg (ok.points _ live).active
        (congrFun tag p) retireTicket (mainBranch high)
        (t:=t) (time:=8*j+135) (peak:=s.size+5) (by
          rw [ite_eq_left seen]
          exact code.mono (by omega) (by change max s.size peak≤_;omega))
      exact full.mono le_rfl (max_le (Nat.le_add_right ..) le_rfl)
    by_cases bottom : rankZero v p live
    · obtain ⟨t,k,z,K,mate',call,heap,free,result,spare,queue,links⟩ :=
        leafPinned_runs v p big live x (hold.reuse prior) old (hold.heap.trans eq) dis ptr handle tag bottom
      have yes : atZero.target x=some true := test_.trans (by simp [bottom])
      have enter := Routine.branch_runs (Q:=high) yes call
      exact ⟨t,finish enter le_rfl (by omega),.inl
        ⟨k,z,K,mate',result,heap,free,spare,queue,links,fun _ => bottom⟩⟩
    · have chosen := (permitted seen).resolve_left bottom
      subst high
      obtain ⟨t,call,heap,kept,entry⟩ := openOccurrence_runs v p live x (hold.reuse prior).ranks
        (hold.layout lay) old origin handle ptr seen
      have no : atZero.target x=some false := test_.trans (by simp [bottom])
      have enter := Routine.branch_runs (P:=leaf) (Q:=openOccurrence.code 0) no call
      have use_ : Chosen x t := ⟨heap,fun i h _ => kept i h⟩
      exact ⟨t,finish enter (by omega) (by omega),.inr ⟨⟨seen,bottom,entry,traversal v p big live seen⟩,
        use_.reuse (hold.reuse prior),heap.trans hold.heap,(kept 33 (by decide)).trans handle⟩⟩
  · obtain ⟨t,k,run,wait,heap,free,same,top,bot,cards,queue⟩ :=
      eraseAndPublish_hidden (mainBranch high) v p big live s ok.ranks eq dis ok.points
        stored reads fb arg tag seen
    have protected_ : Spared H w mate H k mate := ⟨(outside_more same H mate).spare⟩
    obtain ⟨h,fixed,cuts⟩ := ok.cuts
    exact ⟨t,run.mono (by omega) (by omega),.inl ⟨m,k,H,mate,
      ⟨wait,⟨h,fixed.kept protected_,cuts.change top bot⟩,cards⟩,
      heap,free,protected_,queue,old.hidden _ _ _ seen,fun h => (seen h).elim⟩⟩

set_option maxRecDepth 4096 in
theorem dispatchPinned_runs (v : Tagged hs hp j) (p : Point) (big live)
    (s : Desk) (ok : Lift.Layout c v d db ids s m w H mate (some fb))
    (eq : s.heap=w ∪ (book ∪ frame)) (dis : w.Disjoint (book ∪ frame))
    (apart : book.Disjoint frame) (old : Pins v db g book m H d) (origin : Origin c g frame p)
    (stored : Registry.Native.At c.registry c.extra archive v.data.idx.db.links)
    (reads : Preserves archive s.heap)
    (arg : s.reg 33=incidence c p) (tag : c.tag=v.book.tag) :
    let b := (v.erase p big live).ret
    let job := Journal.emitErase v p big live
    ∃t, dispatchPinned.Runs s t (8*j+143) (s.size+5) ∧
      ((∃k z K mate', Lift.Layout c b d db ids t k z K mate' (some fb) ∧
         t.heap=z ∪ (book ∪ frame) ∧ z.Disjoint (book ∪ frame) ∧
         Spared H w mate K z mate' ∧ ReadyQueue c z fb (t.reg 19) job.journal.ret ∧
         Pins b db g book k K d ∧ (Visible v p live → rankZero v p live)) ∨
       (Positive v p big live db m H d t ∧ Lift.Layout c v d db ids t m w H mate (some fb) ∧
         t.heap=s.heap ∧ t.reg 33=incidence c p)) :=
  dispatchChoice_runs v p big live (openOccurrence.code 0) (fun _ => .inr rfl)
    s ok eq dis apart old origin stored reads arg tag

end Owner
end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Lift
