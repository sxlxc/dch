module

public import DCH.Hull.ChartSlotDispatch
import Mathlib.Tactic

/-! The six-field build and promotion loop. The eager and delayed
single-rank builds share their complete execution up to the cleanup
decision. All rows, including retired queue cells, are accounted for
in the peak and the final private arena. -/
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

theorem packed_build (hs : Merger.Spec op rep φ C) (s : Host 20)
    (start : Start s w frame H mate)
    (step : Visit hs m tab cache j a ids seed event rs) (old : Over m H)
    (ptr : s.reg 12=.ptr a) (source : PointsTo d H (s.reg 4) seed)
    (entries : ∀r∈rs,Group.Native.Live d H (content m tab r) (cache.get r)) :
    let cost := (group (BlockState.primary hs) event.inputs).time
    ∃t k K next,∃g : Names,(compile build).Runs s t (1470*cost) (s.size+4*2^j+6*cost) ∧
      Start t k frame K next ∧ Extends H K ∧ (∀i∈H.keys,g i=i) ∧
      PointsTo (directory g d) K (t.reg 13) event.output ∧
      ∃y,build.Runs (window s H) y (210*cost) (H.keys.card+2*2^j+3*cost) ∧
        ∃J,Extends y.heap J ∧ Embeds g ∅ J K := by
  obtain ⟨x,y,native,eager,prev,ext,data⟩ := Delayed.on_heap hs (window s H) step old ptr source entries
  rw [Nat.add_assoc] at native
  obtain ⟨t,k,g,K,next,run,finish,more,rec_⟩ := dispatch start native ext
  refine ⟨t,k,K,next,g,run.mono (by omega) (by omega),finish,more,rec_.held,?_,y,eager,?_⟩
  · change PointsTo _ _ (t.reg (reg 13)) _
    rw [rec_.heap.ports 13];exact points_to rec_.image data
  · exact ⟨_,prev,rec_.image⟩

theorem packed_cascade (hs : Merger.Spec op rep φ C) (s : Host 24)
    (start : Start s w frame H mate)
    (st : Group.Stages hs m tab cache j ids seed events out js rs)
    (unique : ids.Nodup) (old : Over m H)
    (ports : Group.Native.At (window s H) ids (front js .nil))
    (source : PointsTo d H (s.reg 4) seed)
    (entries : ∀r∈rs,Group.Native.Live d H (content m tab r) (cache.get r)) :
    let n := (events.map (charge hs)).sum
    ∃t k K next,∃g : Names,(compile cascade).Runs s t (1470*n+7) (s.size+6*n) ∧
      Start t k frame K next ∧ Extends H K ∧ (∀i∈H.keys,g i=i) ∧
      Group.Native.At (window t K) js (front js .nil) ∧
      PointsTo (directory g d) K (t.reg 4) out ∧
      Reports hs (directory g d) K (s.reg 23) events (t.reg 23) := by
  obtain ⟨x,native,ext,done_,result,log⟩ :=
    Delayed.cascade_runs hs (window s H) st unique old ports source entries
  obtain ⟨t,k,g,K,next,run,finish,more,rec_⟩ := dispatch start native ext
  have held : ∀i∈H.keys,g i=i := rec_.held
  have saved : word g (front js .nil)=front js .nil := by
    rw [←ports.end_];exact live_fixed (start.ready.2 20) held
  refine ⟨t,k,K,next,g,run.mono (by omega) (by omega),finish,more,held,?_,?_,?_⟩
  · have regs (r : Fin 24) : (window t K).reg r=word g (x.reg r) := rec_.heap.ports _
    refine ⟨(regs 12).trans ((congrArg (word g) done_.next).trans saved),
      (regs 20).trans ((congrArg (word g) done_.end_).trans saved),?_,?_⟩
    · rw [regs,done_.zero];rfl
    · rw [regs,done_.flag];simp [Slot.Batch.bit,word]
  · change PointsTo _ _ (t.reg (reg 4)) _
    rw [rec_.heap.ports 4];exact points_to rec_.image result
  · have transferred := moved_reports rec_.image log
    have oldstart : word g ((window s H).reg 23)=s.reg 23 := live_fixed (start.ready.2 23) held
    rw [oldstart] at transferred
    change Reports _ _ _ _ _ (t.reg (reg 23))
    rw [rec_.heap.ports 23];exact transferred

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Lift
