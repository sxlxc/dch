module

public import DCH.Parametric.BucketFootprint
import Mathlib.Tactic

/-! Remove a caller-owned frame from a complete resident edit. Both descriptor reads and the before and after resident images are restricted to the local heap. -/
@[expose] public section
noncomputable section
namespace DCH.IntervalTree.BucketMemory.Native
open PointerMachine HeapFrame Parametric Incidence
open ResidentFleet (Slot)
open Registry.Native (Directory)
open scoped Classical

variable {H : Type} {c : Directory} {e : Registry.Native.Extra} {D : Finset ℕ}
  {page : ℕ→ℕ} {point : ℕ→Point} {h k base after frame : Rows 6} {m b : ℕ→Slot}
  {db : State H} {links : Registry.State}

theorem Joint.attach (old : Joint c e D page point base links m) (eq : h=base ∪ frame) :
    Joint c e D page point h links m := by
  apply old.mono
  intro i hi
  rw [eq,Finmap.lookup_union_left (old.live hi)]

theorem Transition.foreign (step : Transition c e D page point h k m b db)
    (live : area c D m⊆base.keys) (eq : h=base ∪ frame) (dis : base.Disjoint frame)
    (i) (hi : i∈frame) : k.lookup i=frame.lookup i ∧ i∉area c D b := by
  have miss : i∉area c D m := fun h => dis i (live h) hi
  have mem : i∈h.keys := by rw [eq,Finmap.keys_union];exact Finset.mem_union_right _ hi
  refine ⟨(step.frame.rows _ mem miss).trans ?_,step.frame.free mem miss⟩
  rw [eq,Finmap.lookup_union_right (fun h => dis i h hi)]

theorem Transition.restrict (step : Transition c e D page point h k m b db)
    (live : area c D m⊆base.keys) (eq : h=base ∪ frame) (dis : base.Disjoint frame)
    (split_ : k=after ∪ frame) (apart : after.Disjoint frame) :
    Transition c e D page point base after m b db := by
  have before (i) (hi : i∈area c D m) : h.lookup i=base.lookup i := by
    rw [eq,Finmap.lookup_union_left (live hi)]
  have away (i) (hi : i∈frame) := (step.foreign live eq dis _ hi).2
  have read (i) (hi : i∈area c D b) : after.lookup i=k.lookup i := by
    rw [split_,Finmap.lookup_union_left_of_not_in (fun h => away i h hi)]
  have slot {f : ℕ→Slot} {j} (hj : j∈D) {i} (mem : i∈(f j).region j) : i∈area c D f :=
    Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨j,hj,mem⟩)
  refine ⟨step.joint.mono read,step.aligned,⟨?_,?_⟩,step.headers,?_,?_,step.dormant,?_⟩
  · ext i
    by_cases hi : i∈frame
    · have n : i∉base.keys := fun v => dis i v hi
      have p : i∉after.keys := fun v => apart i v hi
      simp [n,p]
    have hf : i∉frame.keys := hi
    have same := Finset.ext_iff.mp step.frame.keys i
    simpa only [eq,split_,Finmap.keys_union,Finset.mem_sdiff,Finset.mem_union,hf,or_false] using same
  · intro i hi outside
    have source : i∈h.keys := by rw [eq,Finmap.keys_union];exact Finset.mem_union_left _ hi
    have keep := step.frame.rows _ source outside
    rw [split_,Finmap.lookup_union_left_of_not_in (dis _ hi),eq,Finmap.lookup_union_left hi] at keep
    exact keep
  · intro i hi
    exact (read _ (slot hi (Finset.mem_insert_self ..))).trans
      ((step.pages _ hi).trans (before _ (slot hi (Finset.mem_insert_self ..))))
  · intro j hj
    have member (f : ℕ→Slot) : (f j).header∈area c D f :=
      slot hj (by simp [ResidentFleet.Slot.region,SecondaryHeader.names])
    have fresh := member b
    rw [step.headers] at fresh
    rw [read _ fresh,←before _ (member m)]
    exact step.extents j hj
  · intro r hr
    have mem (f : ℕ→Slot) : c.nodes.address r∈area c D f :=
      Finset.mem_union_right _ (loc_mem c hr none)
    rw [read _ (mem b),step.descriptors _ hr,before _ (mem m)]

end DCH.IntervalTree.BucketMemory.Native
