module

public import DCH.Hull.ChartSlotVerticalWrite
public import DCH.Hull.ChartSlotVerticalSplice
import Mathlib.Tactic

/-! The live leaf operation runs in the six-field arena, debits its count and clears the inverse on the permanent base. It returns an empty packet and keeps the old occurrence for the upward walk. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary
open PointerMachine HeapFrame JoinDelete.Physical
open Merger.Physical.SourceSplice (setField set_keys set_read)
open scoped Classical
variable {H K J : Rows 9} {base node i j n : ℕ}

namespace Descent
open Merger.Physical.BridgeCode (Script Atom ops assign)
open Lift (Kept)

variable {s t u : Machine} {m k z frame : Rows 6} {mate : ℕ → ℕ}
  {b parent child leaf last : ℕ}

open Merger.Physical (Cell Base)
open Merger.Physical.SourceSplice (Thread HasPayload)
variable {p : Point}

def leafCode : Program :=
  .seq 0 ((assign (.constant 0 7)).code 0)
    (.seq 0 ((put 1 1 3).code 0)
      (.seq 0 ((put 1 8 3).code 0)
        (.seq 0 ((put 1 2 7).code 0)
          (.seq 0 ((put 0 6 3).code 0) ((assign (.clear 0)).code 0)))))

theorem kept_others (cell : Occurrence H base node i) (top : Terminal H node i)
    (prior : Occurrence H b parent child) :
    Occurrence (unlink H node base) b parent child := by
  have rd := unlink_read cell top
  have ne : child≠node := fun eq => payload_ne cell top (eq ▸ prior)
  obtain ⟨x,hx⟩ := prior.baseRow
  obtain ⟨w,hit,nonscalar⟩ := prior.next
  refine ⟨⟨x,?_⟩,?_,⟨w,?_,nonscalar⟩,?_⟩
  · rw [rd];simpa using hx
  · rw [rd];simpa using prior.payload
  · rw [rd];simpa [ne] using hit
  · rw [rd];simpa [ne] using prior.level

set_option maxRecDepth 4096 in
theorem leafCode_runs (ok : Ready s H mate m frame)
    (on_ : Search s H base node i) (end_ : s.reg 3=.nil)
    (path : Vertical H base node i 0) :
    let K := unlink H node base
    ∃t k,leafCode.Runs s t 23 s.size ∧ Ready t K mate k frame ∧
      Kept H m mate K k mate ∧ t.reg 0=.nil ∧
      ∀r : Fin 37,r≠0 → r≠4 → r≠7 → t.reg r=s.reg r := by
  obtain ⟨_,num⟩ := path.origin.2.count
  obtain ⟨_,rd,_⟩ := Option.map_eq_some_iff.mp num
  obtain ⟨_,x⟩ := path.origin.1.baseRow
  obtain ⟨_,hit,_⟩ := Option.map_eq_some_iff.mp x
  have live : node∈H.keys := Finmap.mem_of_lookup_eq_some rd
  have pt : base∈H.keys := Finmap.mem_of_lookup_eq_some hit
  let a := s.put 7 (.scalar 0)
  have start : (assign (.constant 0 7)).exec s=some a := rfl
  have initial : Ready a H mate m frame := ⟨ok.heap,ok.dis,ok.packed_,ok.release⟩
  have nil_ : a.reg 3=.nil := end_
  have top : a.reg 1=.ptr node := on_.at_
  have arg : a.reg 0=.ptr base := on_.base_
  obtain ⟨b,m₁,run₁,same₁,ok₁,keep₁⟩ := put_runs initial top live nil_ (by decide) 1
  obtain ⟨c,m₂,run₂,same₂,ok₂,keep₂⟩ := put_runs ok₁ ((same₁ 1 (by decide)).trans top)
    (by rw [set_keys];exact live) ((same₁ 3 (by decide)).trans nil_) (by decide) 8
  have hold₂ := same₁.then_ same₂
  obtain ⟨d,m₃,run₃,same₃,ok₃,keep₃⟩ := put_runs ok₂ ((hold₂ 1 (by decide)).trans top)
    (by rw [set_keys,set_keys];exact live) (show c.reg 7=.scalar 0 from hold₂ 7 (by decide)) (by decide) 2
  have hold₃ := hold₂.then_ same₃
  obtain ⟨e,m₄,run₄,same₄,ok₄,keep₄⟩ := put_runs ok₃ ((hold₃ 0 (by decide)).trans arg)
    (by rw [set_keys,set_keys,set_keys];exact pt) ((hold₃ 3 (by decide)).trans nil_) (by decide) 6
  have hold₄ := hold₃.then_ same₄
  let t := e.put 0 .nil
  have last_ : (assign (.clear 0)).exec e=some t := rfl
  have run := Routine.seq_runs 0 ((assign (.constant 0 7)).sound 0 start).1
    (Routine.seq_runs 0 run₁ (Routine.seq_runs 0 run₂ (Routine.seq_runs 0 run₃
      (Routine.seq_runs 0 run₄ ((assign (.clear 0)).sound 0 last_).1))))
  have cap₁ : b.size≤s.size := run₁.output_size
  have cap₂ := run₂.output_size
  have cap₃ := run₃.output_size
  have cap₄ := run₄.output_size
  refine ⟨t,m₄,run.mono (by decide) ?_,⟨ok₄.heap,ok₄.dis,ok₄.packed_,ok₄.release⟩,
    ((keep₁.trans keep₂).trans keep₃).trans keep₄,rfl,?_⟩
  · change max s.size (max s.size (max b.size (max c.size (max d.size e.size))))≤s.size
    omega
  · intro r not0 not4 not7
    have kept := hold₄ r not4
    simpa [t,a,Store.put,Function.update_of_ne not0,Function.update_of_ne not7] using kept

end Descent

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary
