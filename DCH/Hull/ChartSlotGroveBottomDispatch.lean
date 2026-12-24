module

public import DCH.Hull.ChartSlotGroveBottomLeaf
public import DCH.Hull.ChartSlotGroveRegister
import Mathlib.Tactic

/-! The ordinary remove instruction preserves the represented forest whenever the live ticket names a rank-zero slot. The alternate continuation is unrestricted. -/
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

theorem bottom_visible (v : Tagged hs hp j) (p : Point) (live : p∈v.data.live)
    (bottom : rankZero v p live) : Visible v p live := by
  unfold Visible
  rw [leaf_lines v p live bottom,single_chain]
  exact List.mem_cons_self

set_option maxRecDepth 4096 in
theorem dispatchBottom_runs {past : Grove.Archived rep j} (v : Tagged hs hp j) (p : Point) (big live)
    (miss high : Routine 37 6)
    (s : Desk) (ok : Lift.Layout c v d db ids s m w H mate (some fb))
    (eq : s.heap=w ∪ (book ∪ frame)) (dis : w.Disjoint (book ∪ frame))
    (apart : book.Disjoint frame) (old : Pins v db g book m H d) (origin : Origin c g frame p)
    (stored : Registry.Native.At c.registry c.extra archive v.data.idx.db.links)
    (reads : Preserves archive s.heap)
    (arg : s.reg 33=incidence c p) (tag : c.tag=v.book.tag)
    (bottom : rankZero v p live) (prior : Grove.ArchivedForest v past d db m H) :
    let b := (v.erase p big live).ret
    let job := Journal.emitErase v p big live
    ∃t k z K mate', (removeWith miss high).Runs s t (8*j+143) (s.size+5) ∧
      Lift.Layout c b d db ids t k z K mate' (some fb) ∧
      t.heap=z ∪ (book ∪ frame) ∧ z.Disjoint (book ∪ frame) ∧
      Kept H w mate K z mate' ∧ ReadyQueue c z fb (t.reg 19) job.journal.ret ∧
      Pins b db g book k K d ∧ Grove.ArchivedForest b (retireArchive v past p big live) d db k K := by
  obtain ⟨_,_,state⟩ := ok.ranks
  have seen := bottom_visible v p live bottom
  let u := unpacked s (ownerAt c v p)
  have layout_ : Lift.Layout c v d db ids u m w H mate (some fb) := marked_layout ok
  have lay : Layout book w frame u := Layout.opened eq dis apart
  obtain ⟨x,run,hold,ptr,test_⟩ := probe_runs v p live big u layout_.ranks lay (old.position state)
    origin arg seen
  have size : x.size=s.size := congrArg (fun h : Rows 6 => h.keys.card) hold.heap
  have handle : x.reg 33=incidence c p := (hold.same 33 (by decide) (by decide)).trans arg
  obtain ⟨t,k,z,K,mate',call,heap,free,result,spare,queue,links,trees⟩ :=
    leaf_forest v p big live x (hold.reuse layout_) old (hold.heap.trans eq) dis ptr handle tag bottom prior
  have yes : atZero.target x=some true := test_.trans (by simp [bottom])
  have entry := Routine.branch_runs (Q:=high) yes call
  have code := Routine.seq_runs 0 run entry
  have full := eraseEntry_runs v p live s stored reads arg (ok.points _ live).active
    (congrFun tag p) miss (mainBranch high)
    (t:=t) (time:=8*j+135) (peak:=s.size+5) (by
      rw [ite_eq_left seen]
      exact code.mono (by omega) (by change max s.size (max x.size (x.size+5))≤_;omega))
  exact ⟨t,k,z,K,mate',full.mono le_rfl (max_le (Nat.le_add_right ..) le_rfl),
    result,heap,free,spare,queue,links,trees⟩

end Owner
end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Lift
