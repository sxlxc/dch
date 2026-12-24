module

public import DCH.Hull.ChartGroupPackedCommands
import Mathlib.Tactic

/-! Compile every promotion and the initial singleton to the chart heap, charging both parts of every newly allocated row. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Lift
open PointerMachine HeapFrame Parametric Kinetic Epoch.Group Group.Native
open Merger.Physical (Extends Cell)
open Outer (Block)
open scoped Classical

variable {σ : Type} {op : Merger.Operations σ}
  {rep : σ → Merger.Inputs → Merger.LocatorTable → Prop} {φ : σ → ℕ} {C : ℕ}
  {hs : Merger.Spec op rep φ C} {d : JoinDelete.Physical.Directory}
  {w z : Word} {H K : Rows 9} {g : Names} {event : Outer.Birth rep}
  {events : List (Outer.Birth rep)} {b : Block rep} {bs : List (Block rep)}


open Outer.Catalog
variable {j : ℕ} {V : Type} {D : ℕ → ℕ} {hp : VerticalHeap V D}
  {m frame : Rows 6} {mate : ℕ → ℕ}

def packPublications := compile enqueueAll

theorem packed_publish (v : Tagged hs hp j) (p : Point) (big room fresh_) (s : Host 24)
    (start : Start s m frame H mate)
    (leaf : PointsTo d H (s.reg 22) ((BlockState.primary hs).singleton p).ret)
    (log : Reports hs d H .nil (v.data.frame.add p big room fresh_).data.primary.births (s.reg 23)) :
    let price := (Journal.emitAdd v p big room fresh_).primary
    let es := (v.data.frame.add p big room fresh_).data.primary.births
    ∃t k K next,∃g : Names,packPublications.Runs s t (448*price+203) (s.size+4*price+2) ∧
      Start t k frame K next ∧ Extends H K ∧ (∀i∈H.keys,g i=i) ∧
      t.reg 4=s.reg 4 ∧ t.reg 22=s.reg 22 ∧
      Group.Native.Commands (directory g d) K (t.reg 6) (added p es) := by
  obtain ⟨u,run,ext,root,saved,out⟩ := enqueueAll_runs v p big room fresh_ (window s H) leaf log
  rw [←defer_eq growing_enqueueAll] at run
  obtain ⟨t,k,g,K,next,exec,ready,growth,receipt⟩ := dispatch start run ext
  have held := receipt.held
  refine ⟨t,k,K,next,g,exec.mono (by omega) (by omega),ready,growth,held,?_,?_,?_⟩
  · change t.reg (reg 4)=_
    rw [receipt.heap.ports 4,row_apply,root]
    exact live_fixed (start.ready.2 4) held
  · change t.reg (reg 22)=_
    rw [receipt.heap.ports 22,row_apply,saved]
    exact live_fixed (start.ready.2 22) held
  · change Group.Native.Commands _ _ (t.reg (reg 6)) _
    rw [receipt.heap.ports 6];exact moved_commands receipt.image out

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Lift
