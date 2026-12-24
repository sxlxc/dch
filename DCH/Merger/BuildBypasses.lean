module

public import DCH.Merger.BridgeEvent
import Mathlib.Tactic

/-! # Constructing the two saved records of a damaged geometric bridge -/

@[expose] public section
noncomputable section
namespace DCH.Merger
open Set
open scoped Classical

namespace RemoveBridges

/-- The left contact and its source belong to the same input, as do the
right contact and its source. A deleted left contact uses its successor.
A deleted right contact uses its predecessor. -/
def pairEntry (S T : Finset Point) (v : SpliceView) (edge sources : Edge) (right : Bool) : Option Edge :=
  if right then entry (some sources.2) edge.2 v.old v.leftEnd S
  else entry (some sources.1) edge.1 v.old v.rightEnd T

theorem entry_spec {s c r : Point} {n : Option Point} {T : Finset Point} {e : Edge} :
    entry (some s) c r n T = some e ↔ ∃ t, (if c=r then n else some c) = some t ∧
      t ∉ upperClosure T ∧ s ≠ t ∧ (s,t) = e := by
  by_cases eq : c=r
  · cases n <;> simp [entry,eq,and_assoc]
  · simp [entry,eq,and_assoc]

theorem old_left_outside {S T : Finset Point} {l r a b : Point}
    (e : BridgeEvent S T l r a b) (edge : Adjacent (upperVertices (S ∪ T : Finset Point)) l r)
    (ls : l ∈ S) (rt : r ∈ T) : l ∉ upperClosure T := by
  have lv := upperVertex_persists (upperClosure_mono
    (show (↑S : Set Point) ⊆ ↑(S ∪ T : Finset Point) from Finset.subset_union_left)) edge.1 ls
  exact (e.arc_outside edge ls rt).1 lv ⟨le_rfl,(e.sources edge ls rt).2.2.1⟩

theorem old_right_outside {S T : Finset Point} {l r a b : Point}
    (e : BridgeEvent S T l r a b) (edge : Adjacent (upperVertices (S ∪ T : Finset Point)) l r)
    (ls : l ∈ S) (rt : r ∈ T) : r ∉ upperClosure S := by
  have rv := upperVertex_persists (upperClosure_mono
    (show (↑T : Set Point) ⊆ ↑(S ∪ T : Finset Point) from Finset.subset_union_right)) edge.2.1 rt
  exact (e.arc_outside edge ls rt).2 rv ⟨(e.sources edge ls rt).2.2.2.2.1,le_rfl⟩

/-- Under a surviving left contact, any previously outside vertex
other than the source or target is protected by the actual entry. -/
theorem surviving_left_entry {S T : Finset Point} {v : SpliceView} {l r a b p : Point}
    (e : BridgeEvent S T l r a b) (edge : Adjacent (upperVertices (S ∪ T : Finset Point)) l r)
    (ls : l ∈ S) (rt : r ∈ T) (survived : l ≠ v.old) (pv : p ∈ upperVertices S)
    (outside : p ∉ upperClosure T) (span : p.1 ∈ Ioo l.1 r.1) (notSource : p ≠ a) :
    pairEntry S T v (l,r) (a,b) false = some (a,l) ∧ p.1 ∈ Ioo l.1 a.1 := by
  have upto := ((e.covers edge ls rt ⟨span.1.le,span.2.le⟩).1 pv outside).2
  have strict := lt_of_le_of_ne upto (fun eq => notSource (upperVertex_x_injective pv (e.sources edge ls rt).1 eq))
  have ne : a ≠ l := fun eq => (span.1.trans strict).ne (congrArg Prod.fst eq.symm)
  exact ⟨entry_spec.mpr ⟨l,by simp [survived],old_left_outside e edge ls rt,ne,rfl⟩,span.1,strict⟩

theorem surviving_right_entry {S T : Finset Point} {v : SpliceView} {l r a b p : Point}
    (e : BridgeEvent S T l r a b) (edge : Adjacent (upperVertices (S ∪ T : Finset Point)) l r)
    (ls : l ∈ S) (rt : r ∈ T) (survived : r ≠ v.old) (pv : p ∈ upperVertices T)
    (outside : p ∉ upperClosure S) (span : p.1 ∈ Ioo l.1 r.1) (notSource : p ≠ b) :
    pairEntry S T v (l,r) (a,b) true = some (b,r) ∧ p.1 ∈ Ioo b.1 r.1 := by
  have fromB := ((e.covers edge ls rt ⟨span.1.le,span.2.le⟩).2 pv outside).1
  have strict := lt_of_le_of_ne fromB (fun eq => notSource (upperVertex_x_injective (e.sources edge ls rt).2.1 pv eq).symm)
  have ne : b ≠ r := fun eq => (strict.trans span.2).ne (congrArg Prod.fst eq)
  exact ⟨entry_spec.mpr ⟨r,by simp [survived],old_right_outside e edge ls rt,ne,rfl⟩,strict,span.2⟩

/-- Replacing the left contact shortens the old protected arc exactly
to its saved successor, charging the successor itself as a boundary. -/
theorem deleted_left_entry {S T S' : Finset Point} {v : SpliceView} (h : v.Valid S S') {t r a b p : Point}
    (e : BridgeEvent S T v.old r a b) (edge : Adjacent (upperVertices (S ∪ T : Finset Point)) v.old r)
    (oldS : v.old ∈ S) (rt : r ∈ T) (succ : v.rightEnd = some t) (pv : p ∈ upperVertices S)
    (outside : p ∉ upperClosure T) (span : p.1 ∈ Ioo v.old.1 r.1) (notSource : p ≠ a) (notTarget : p ≠ t) :
    pairEntry S T v (v.old,r) (a,b) false = some (a,t) ∧ p.1 ∈ Ioo t.1 a.1 := by
  have upto := ((e.covers edge oldS rt ⟨span.1.le,span.2.le⟩).1 pv outside).2
  have high := lt_of_le_of_ne upto (fun eq => notSource (upperVertex_x_injective pv (e.sources edge oldS rt).1 eq))
  have low := lt_of_le_of_ne (h.right_target_covers succ pv span.1)
    (fun eq => notTarget (upperVertex_x_injective (h.old_right_link succ).2.1 pv eq).symm)
  have ne : a ≠ t := fun eq => (low.trans high).ne (congrArg Prod.fst eq.symm)
  exact ⟨entry_spec.mpr ⟨t,by simp [succ],h.right_target_outside edge rt succ pv outside span,ne,rfl⟩,low,high⟩

theorem deleted_right_entry {S T T' : Finset Point} {v : SpliceView} (h : v.Valid T T') {l t a b p : Point}
    (e : BridgeEvent S T l v.old a b) (edge : Adjacent (upperVertices (S ∪ T : Finset Point)) l v.old)
    (ls : l ∈ S) (oldT : v.old ∈ T) (prev : v.leftEnd = some t) (pv : p ∈ upperVertices T)
    (outside : p ∉ upperClosure S) (span : p.1 ∈ Ioo l.1 v.old.1) (notSource : p ≠ b) (notTarget : p ≠ t) :
    pairEntry S T v (l,v.old) (a,b) true = some (b,t) ∧ p.1 ∈ Ioo b.1 t.1 := by
  have fromB := ((e.covers edge ls oldT ⟨span.1.le,span.2.le⟩).2 pv outside).1
  have low := lt_of_le_of_ne fromB (fun eq => notSource (upperVertex_x_injective (e.sources edge ls oldT).2.1 pv eq).symm)
  have high := lt_of_le_of_ne (h.left_target_covers prev pv span.2)
    (fun eq => notTarget (upperVertex_x_injective pv (h.old_left_link prev).1 eq))
  have ne : b ≠ t := fun eq => (low.trans high).ne (congrArg Prod.fst eq)
  have swapped : Adjacent (upperVertices (T ∪ S : Finset Point)) l v.old := by rwa [Finset.union_comm]
  exact ⟨entry_spec.mpr ⟨t,by simp [prev],h.left_target_outside swapped ls prev pv outside span,ne,rfl⟩,low,high⟩

end RemoveBridges
end DCH.Merger
