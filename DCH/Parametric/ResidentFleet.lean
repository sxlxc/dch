module

public import DCH.Parametric.SecondaryEpochEdit
import Mathlib.Tactic

/-! Resident headers on a shared hierarchy heap have disjoint live regions.
A single native call updates its resident and preserves the whole fleet. -/
@[expose] public section
noncomputable section
namespace DCH.Parametric.ResidentFleet
open PointerMachine HeapFrame SecondaryHeader
open Incremental.ResidentBase (Image legal edited editCost)
open scoped Classical

structure Slot where
  header : ℕ
  image : Image
  history : ℕ

def Slot.region (v : Slot) (r : ℕ) := insert r (names v.image v.header)
def region (D : Finset ℕ) (m : ℕ→Slot) := D.biUnion (fun r => (m r).region r)
def assets (D : Finset ℕ) (m : ℕ→Slot) := ∑r∈D,(m r).image.credit

structure Rep (h : Rows 6) (D : Finset ℕ) (m : ℕ→Slot) : Prop where
  slots : ∀r∈D,At h r (m r).header (m r).image (m r).history
  apart : ∀r∈D,∀s∈D,r≠s → Disjoint ((m r).region r) ((m s).region s)

structure Frame (h k : Rows 6) (A B : Finset ℕ) : Prop where
  keys : k.keys\B=h.keys\A
  rows : ∀i∈h.keys,i∉A → k.lookup i=h.lookup i

theorem Frame.free {h k A B} (f : Frame h k A B) {i} (live : i∈h.keys) (out : i∉A) : i∉B := by
  have hmem : i∈h.keys\A := Finset.mem_sdiff.mpr ⟨live,out⟩
  rw [←f.keys] at hmem
  exact (Finset.mem_sdiff.mp hmem).2

theorem Frame.trans {h k l A B C} (f : Frame h k A B) (g : Frame k l B C) : Frame h l A C := by
  refine ⟨g.keys.trans f.keys,?_⟩
  intro i hi out
  have live : i∈k.keys\B := f.keys ▸ Finset.mem_sdiff.mpr ⟨hi,out⟩
  obtain ⟨hk,free⟩ := Finset.mem_sdiff.mp live
  exact (g.rows _ hk free).trans (f.rows _ hi out)

theorem Frame.extend {h k A B} (f : Frame h k A B) (C : Finset ℕ) : Frame h k (A∪C) (B∪C) := by
  refine ⟨?_,fun i hi out => f.rows i hi (fun hx => out (Finset.mem_union_left _ hx))⟩
  ext i
  have hmem := Finset.ext_iff.mp f.keys i
  simp only [Finset.mem_sdiff,Finset.mem_union] at *
  tauto

theorem slot_live {h r} {v : Slot} (rep : At h r v.header v.image v.history) : v.region r⊆h.keys := by
  obtain ⟨page,rd,_⟩ := rep.ports
  obtain ⟨head,lk,_⟩ := rep.header
  exact Finset.insert_subset (Finmap.mem_of_lookup_eq_some rd)
    (Finset.insert_subset (Finmap.mem_of_lookup_eq_some lk) rep.state.live)

theorem slot_mono {h k r} {v : Slot} (old : At h r v.header v.image v.history)
    (same : ∀i∈v.region r,k.lookup i=h.lookup i) : At k r v.header v.image v.history := by
  obtain ⟨page,rd,slots⟩ := old.ports
  obtain ⟨head,lk,fields⟩ := old.header
  exact ⟨⟨_,(same _ (by simp [Slot.region])).trans rd,slots⟩,
    ⟨_,(same _ (by simp [Slot.region,names])).trans lk,fields⟩,
    old.state.mono (fun i hi => same i (by simp [Slot.region,names,hi])),
    old.distinct,old.resident_external,old.header_external,old.count⟩

def changed (m : ℕ→Slot) (r : ℕ) (w : Image) (erase : Bool) :=
  Function.update m r ⟨(m r).header,w,nextHistory erase (m r).history w.points.card⟩

theorem region_split (D : Finset ℕ) (m : ℕ→Slot) {r} (mem : r∈D) :
    region D m=names (m r).image (m r).header ∪ insert r (region (D.erase r) m) := by
  have split := Finset.insert_erase mem
  unfold region
  conv_lhs => rw [←split,Finset.biUnion_insert]
  ext i
  simp only [Slot.region,Finset.mem_union,Finset.mem_insert];tauto

theorem other_regions (D : Finset ℕ) (m : ℕ→Slot) (r w erase) :
    region (D.erase r) (changed m r w erase)=region (D.erase r) m := by
  apply Finset.biUnion_congr rfl
  intro j hj
  simp [changed,(Finset.mem_erase.mp hj).1]

theorem Rep.update {h k D m r w erase} (old : Rep h D m) (here : r∈D)
    (new_ : At k r (m r).header w (nextHistory erase (m r).history w.points.card))
    (frame : Frame h k (names (m r).image (m r).header) (names w (m r).header)) :
    Rep k D (changed m r w erase) ∧ Frame h k (region D m) (region D (changed m r w erase)) := by
  let v := changed m r w erase
  have other {j} (hj : j≠r) : v j=m j := Function.update_of_ne hj ..
  have keep {j} (hj : j∈D) (ne : j≠r) {i} (hi : i∈(m j).region j) :
      i∈h.keys ∧ i∉(m r).region r :=
    ⟨slot_live (old.slots j hj) hi,Finset.disjoint_left.mp (old.apart j hj r here ne) hi⟩
  have separate {j} (hj : j∈D) (ne : j≠r) : Disjoint ((v j).region j) ((v r).region r) := by
    rw [other ne]
    apply Finset.disjoint_left.mpr
    intro i hi hm
    obtain ⟨live,away⟩ := keep hj ne hi
    have apart := frame.free live (fun hx => away (Finset.mem_insert_of_mem hx))
    simp only [v,changed,Function.update_self,Slot.region,Finset.mem_insert] at hm
    rcases hm with eq|hx
    · exact away (Finset.mem_insert.mpr (Or.inl eq))
    · exact apart hx
  constructor
  · refine ⟨?_,?_⟩
    · intro j hj
      by_cases ne : j=r
      · simpa [changed,ne] using new_
      · change At k j (v j).header (v j).image (v j).history
        rw [other ne]
        apply slot_mono (old.slots j hj)
        intro i hi
        obtain ⟨live,out⟩ := keep hj ne hi
        exact frame.rows i live (fun hx => out (Finset.mem_insert_of_mem hx))
    · intro j hj l hl ne
      change Disjoint ((v j).region j) ((v l).region l)
      by_cases e : l=r
      · subst l;exact separate hj ne
      by_cases e' : j=r
      · subst j;exact (separate hl e).symm
      rw [other e,other e'];exact old.apart j hj l hl ne
  · rw [region_split _ m here,region_split _ (changed m r w erase) here,other_regions]
    simpa [changed] using frame.extend (insert r (region (D.erase r) m))

theorem assets_update (D : Finset ℕ) (m : ℕ→Slot) {r} (here : r∈D) (w erase) :
    assets D (changed m r w erase)+(m r).image.credit=assets D m+w.credit := by
  unfold assets
  rw [←Finset.sum_erase_add _ _ here,←Finset.sum_erase_add D (fun i => (m i).image.credit) here]
  have same : ∑i∈D.erase r,((changed m r w erase) i).image.credit=∑i∈D.erase r,(m i).image.credit :=
    Finset.sum_congr rfl (fun i hi => by simp [changed,(Finset.mem_erase.mp hi).1])
  rw [same]
  simp only [changed,Function.update_self];omega

end DCH.Parametric.ResidentFleet
