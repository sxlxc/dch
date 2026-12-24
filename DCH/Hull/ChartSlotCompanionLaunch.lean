module

public import DCH.Hull.ChartSlotCompanionOpen
import Mathlib.Tactic

/-! Execute and suspend a live packed call while preserving both address maps. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Lift.Companion
open PointerMachine HeapFrame FingerTree.Code.Flow
open Merger.Physical.BridgeCode (Script Atom ops assign)
open scoped Classical

variable {R i j z b n : ℕ} {H K : Rows 11} {h k : Rows 9} {xs : Links}
  {w t : Word} {v : Fields} {r : Record}

open Reserve (Sealed high)
open Protection (Guard data)
variable {tm time peak used quota : ℕ} {a c : Raw R} {s u : Wide R}
  {m n : Reserve9.Host R} {P : Code R} {f g : Names}

variable {e t : Packed R} {back : Names} {frame area : Rows 6} {mate : ℕ → ℕ}

open Merger.Physical (Extends)
def launch (P : Code R) := Lift.program (firstPart P)
def resume (P : Code R) := Lift.program (nextPart P)
def finish (P : Code R) := Lift.program (lastPart P)

theorem launch_runs (start : Start e area frame h mate) (go : P.Runs (native e h) a time peak) :
    ∃t k K next used, (launch P).Runs e t (7*(27*used+7)) (e.size+2*(1+used)) ∧
      Start t k frame K next ∧ Kept h area mate K k next ∧ used≤44*time+9 ∧
      Nonempty (Open h a time used t k frame K next) := by
  obtain ⟨u,used,f,m,H,z,xs,run,held⟩ := first_runs (s:=window e h) start.ready go
  obtain ⟨t,k,g,K,next,sim,out⟩ := translated (first_growing P) run start.ready start.data
  have live := renamed_opened (a:=u) held.live out.image
  have eq : t.reg ∘ Lift.reg=HeapFrame.row g u.reg := funext out.heap.ports
  refine ⟨t,k,K,next,used,sim.mono le_rfl (by omega),⟨?_,?_⟩,out.retains,held.raw.paid,
    ⟨u,f,m,H,z,xs,g,held,out.image,out.heap,out.held⟩⟩
  · rw [eq];exact live
  · rw [eq];exact out.heap

variable (st : Open h a tm used e area frame k mate)

theorem Open.translated {A : Code (R+10)} {u : Wide R}
    (grow : RecordFields.Growing A) (run : A.Runs st.src u time peak) :
    ∃t w g K next,(Lift.program A).Runs e t (7*time) (e.size+2*(peak-st.src.size)) ∧
      Start t w frame K next ∧ Kept k area mate K w next ∧
      Embeds g ∅ u.heap K ∧ Lift.View K (HeapFrame.row g u.reg) t w frame next ∧
      (∀i∈h.keys,g i=i) := by
  have bound := run.output_size
  obtain ⟨pc,halt,path⟩ := run
  have init : Lift.Sim A (A.state A.first st.src) e area frame st.translator k mate :=
    ⟨st.internal.live,st.image,st.fields⟩
  obtain ⟨t,w,g,K,next,actual,done_,pr,ret⟩ := simulate_trace grow path init
  have delta : t.size+2*st.src.size=e.size+2*u.size := pr.delta
  have current : Opened K (HeapFrame.row g u.reg) :=
    renamed_opened (a:=u) done_.live done_.names
  have eq : t.reg ∘ Lift.reg=HeapFrame.row g u.reg := funext done_.fields.ports
  refine ⟨t,w,g,K,next,⟨Lift.entry A pc,?_,actual.weaken le_rfl (by omega)⟩,
    ⟨?_,?_⟩,ret,done_.names,done_.fields,
    fun i hi => (pr.old i (st.internal.old hi)).trans (st.fixed _ hi)⟩
  · simp [Lift.entry,instr,halt]
    rfl
  · rw [eq];exact current
  · rw [eq];exact done_.fields

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Lift.Companion
