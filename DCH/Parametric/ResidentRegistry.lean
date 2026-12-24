module

public import DCH.Parametric.RegistryRegister
public import DCH.Parametric.RegistryEnumerate
public import DCH.Parametric.ResidentBatch
import Mathlib.Tactic

/-! One heap carries the resident charts, the three incidence lists,
and immutable geometric payloads of registered lines. -/
@[expose] public section
noncomputable section
namespace DCH.IntervalTree.BucketMemory.Native
open PointerMachine HeapFrame Parametric
open Registry.Native (Directory Lane Kind loc Closed)
open ResidentFleet (Slot)
open scoped Classical

def storage (c : Directory) := c.nodes.live.image c.nodes.address ∪ c.areaAll
theorem loc_mem (c : Directory) {u} (hu : u∈c.nodes.live) (k : Kind) : loc c k u∈storage c := by
  cases k with
  | none => exact Finset.mem_union_left _ (Finset.mem_image_of_mem c.nodes.address hu)
  | some k => exact Finset.mem_union_right _ (c.inside k (Finset.mem_image_of_mem (c.link k) hu))

theorem storage_live {c e h l} (ok : Registry.Native.At c e h l) : storage c⊆h.keys := by
  intro a ha
  rcases Finset.mem_union.mp ha with desc|link
  · obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp desc;exact ok.loc_live none hu
  · have each (k : Lane) (hit : a∈c.area k) : a∈h.keys := by
      obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hit;exact ok.loc_live (some k) hu
    rcases Finset.mem_union.mp link with both|z
    · rcases Finset.mem_union.mp both with a|c;exact each .actual a;exact each .canonical c
    · exact each .settled z

structure Labels (c : Directory) (h : Rows 6) (page : ℕ→ℕ) (point : ℕ→Point) : Prop where
  heads : ∀u,Incidence.Ref.head u∈c.nodes.live → ∃r,h.lookup (c.nodes.address (.head u))=some r ∧ r 3=.ptr (page u)
  points : ∀i,Incidence.Ref.line i∈c.nodes.live → ∃r,h.lookup (c.nodes.address (.line i))=some r ∧ r 4=.scalar (point i).1 ∧ r 5=.scalar (point i).2

theorem Labels.mono {c h k page point} (v : Labels c h page point)
    (same : ∀r∈c.nodes.live,k.lookup (c.nodes.address r)=h.lookup (c.nodes.address r)) : Labels c k page point := by
  constructor
  · intro u hu;obtain ⟨r,rd,out⟩ := v.heads u hu;exact ⟨r,(same _ hu).trans rd,out⟩
  · intro i hi;obtain ⟨r,rd,out⟩ := v.points i hi;exact ⟨r,(same _ hi).trans rd,out⟩

structure Joint (c : Directory) (e : Registry.Native.Extra) (D : Finset ℕ) (page : ℕ→ℕ) (point : ℕ→Point)
    (h : Rows 6) (links : Registry.State) (m : ℕ→Slot) : Prop where
  registry : Registry.Native.At c e h links
  closed : Closed c links
  labels : Labels c h page point
  fleet : ResidentFleet.Rep h D m
  apart : Disjoint (storage c) (ResidentFleet.region D m)
  allocated : ∀u,Incidence.Ref.head u∈c.nodes.live → page u∈D

theorem Joint.incidence {c e D page point h l m k l'} (old : Joint c e D page point h l m)
    (registry : Registry.Native.At c e k l') (closed : Closed c l')
    (same : ∀i,i∉c.areaAll → k.lookup i=h.lookup i) : Joint c e D page point k l' m := by
  have free (r) (hr : r∈c.nodes.live) : c.nodes.address r∉c.areaAll := by
    have no (j : Lane) := Finset.disjoint_left.mp (c.separate j) (Finset.mem_image_of_mem c.nodes.address hr)
    simp only [Registry.Native.Directory.areaAll,Finset.mem_union,not_or];exact ⟨⟨no _,no _⟩,no _⟩
  refine ⟨registry,closed,old.labels.mono (fun r hr => same _ (free _ hr)),⟨?_,old.fleet.apart⟩,old.apart,old.allocated⟩
  intro r hr
  apply ResidentFleet.slot_mono (old.fleet.slots r hr)
  intro i hi
  have ext_ := Finset.disjoint_right.mp old.apart (Finset.mem_biUnion.mpr ⟨r,hr,hi⟩)
  exact same _ (fun hx => ext_ (Finset.mem_union_right _ hx))

theorem Joint.resident {c e D page point h l m k b} (old : Joint c e D page point h l m)
    (fleet : ResidentFleet.Rep k D b) (frame : ResidentFleet.Frame h k (ResidentFleet.region D m) (ResidentFleet.region D b)) :
    Joint c e D page point k l b := by
  have outside (i) (hi : i∈storage c) := Finset.disjoint_left.mp old.apart hi
  have live := storage_live old.registry
  have same (i) (hi : i∈storage c) := frame.rows i (live hi) (outside i hi)
  exact ⟨old.registry.mono (fun j r hr => same _ (loc_mem c hr j)),old.closed,old.labels.mono (fun r hr => same _ (loc_mem c hr none)),
    fleet,Finset.disjoint_left.mpr (fun i hi => frame.free (live hi) (outside i hi)),old.allocated⟩

end DCH.IntervalTree.BucketMemory.Native
