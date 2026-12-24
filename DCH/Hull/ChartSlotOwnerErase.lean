module

public import DCH.Hull.ChartSlotOwnerLeaf
import Mathlib.Tactic

/-! A single charged machine covers every hidden deletion and every bottom-rank deletion. The remaining branch starts at an identified nontrivial visible root. -/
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
variable {fb : Fallback} {archive : Rows 6}

def mainBranch (fork : Code37) := Routine.seq 0 probe (.branch atZero leaf fork)
def remove (fork : Code37) := eraseAndPublish (mainBranch fork)

theorem marked_layout {owner : Word}
    (ok : Lift.Layout c v d db ids s m w H mate (some fb)) :
    Lift.Layout c v d db ids (unpacked s owner) m w H mate (some fb) := by
  obtain ⟨h,fixed,cuts⟩ := ok.cuts
  have same : handles (ports (unpacked s owner))=handles (ports s) := by funext i;fin_cases i <;> rfl
  exact ⟨same.symm ▸ ok.ranks,⟨h,fixed,cuts.change rfl rfl⟩,ok.points⟩

set_option maxRecDepth 4096 in
theorem remove_runs (fork : Code37) (v : Tagged hs hp j) (p : Point) (big live)
    (s : Desk) (ok : Lift.Layout c v d db ids s m w H mate (some fb))
    (eq : s.heap=w ∪ (book ∪ frame)) (dis : w.Disjoint (book ∪ frame))
    (apart : book.Disjoint frame) (old : Position v db g book) (origin : Origin c g frame p)
    (stored : Registry.Native.At c.registry c.extra archive v.data.idx.db.links)
    (reads : Preserves archive s.heap)
    (arg : s.reg 33=incidence c p) (tag : c.tag=v.book.tag)
    (simple : Visible v p live → rankZero v p live) :
    let b := (v.erase p big live).ret
    let job := Journal.emitErase v p big live
    ∃t k z K mate',(remove fork).Runs s t (8*j+143) (s.size+5) ∧
      Lift.Layout c b d db ids t k z K mate' (some fb) ∧
      t.heap=z ∪ (book ∪ frame) ∧ z.Disjoint (book ∪ frame) ∧
      Spared H w mate K z mate' ∧ ReadyQueue c z fb (t.reg 19) job.journal.ret ∧ Position b db g book := by
  by_cases seen : Visible v p live
  · have bottom := simple seen
    let u := unpacked s (ownerAt c v p)
    have prior : Lift.Layout c v d db ids u m w H mate (some fb) := marked_layout ok
    have lay : Layout book w frame u := Layout.opened eq dis apart
    obtain ⟨x,run,hold,ptr,test_⟩ := probe_runs v p live big u prior.ranks lay old origin arg seen
    have size : x.size=s.size := congrArg (fun h : Rows 6 => h.keys.card) hold.heap
    obtain ⟨t,k,z,K,mate',call,heap,free,result,spare,queue⟩ :=
      leaf_runs v p big live x (hold.reuse prior) (hold.heap.trans eq) dis ptr
        ((hold.same 33 (by decide) (by decide)).trans arg) tag bottom
    have yes : atZero.target x=some true := test_.trans (by simp [bottom])
    have enter := Routine.branch_runs (Q:=fork) yes call
    have code := Routine.seq_runs 0 run enter
    have full := eraseEntry_runs v p live s stored reads arg (ok.points _ live).active
      (congrFun tag p) retireTicket (mainBranch fork)
      (t:=t) (time:=8*j+135) (peak:=s.size+5) (by
        rw [ite_eq_left seen]
        exact code.mono (by omega) (by change max s.size (max x.size (x.size+5))≤_;omega))
    exact ⟨t,k,z,K,mate',full.mono le_rfl (max_le (Nat.le_add_right ..) le_rfl),result,
      heap,free,spare,queue,old.bottom _ _ _ bottom⟩
  · obtain ⟨t,k,run,wait,heap,free,same,top,bot,cards,queue⟩ :=
      eraseAndPublish_hidden (mainBranch fork) v p big live s ok.ranks eq dis ok.points
        stored reads fb arg tag seen
    have protected_ : Spared H w mate H k mate := ⟨(outside_more same H mate).spare⟩
    obtain ⟨h,fixed,cuts⟩ := ok.cuts
    exact ⟨t,m,k,H,mate,run.mono (by omega) (by omega),
      ⟨wait,⟨h,fixed.kept protected_,cuts.change top bot⟩,cards⟩,
      heap,free,protected_,queue,old.hidden _ _ _ seen⟩

end Owner
end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Lift
