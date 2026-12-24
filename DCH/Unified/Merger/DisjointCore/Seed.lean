module
public import DCH.Unified.Merger.DisjointCore.Representation
public import DCH.Unified.Merger.CertRefine.Decomposition
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCore
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open TieBookWrapper (Heap Row leftRead rightRead)
open scoped Classical

open PerturbCmp Filter
open CertRefine.PerturbBridge (west east evaluated seeded Seeded hull decode)
open TieBookWrapper (Padded padded initial)
open Rim

theorem initial_sources (I : Inputs) :
    source I ∅ false = west I ∧ source I ∅ true = east I := by
  simp [source,west,east,show real ∅ false = (fun p => ⟨p,.left⟩) by funext p; simp [real]]
  rfl

private theorem guard_bridge {R : Finset Point} {f : Rim.Frame} (I : Inputs) (legal : I.Legal)
    (hs : f.Suitable R) (sub : I.points ⊆ R) (C : Tie.Coding (f.full R)) :
    let J := C.paint ∅ (f.pad I)
    (initialBridges J.left J.right).1 ≠ [] := by
  intro J
  let top := C.top (f.pad I) ∅
  have domain := Tie.confined f sub
  have ok : J.Legal := C.legal domain (hs.legal sub legal) ∅
  have apart : Disjoint J.left.toFinset J.right.toFinset := C.disjoint domain ∅
  have shape : J.visible = [top f.outer.left] ++ top f.gate.left ::
      (f.inner.wrap I.visible ++ [f.gate.right,f.outer.right]).map top := by
    unfold J
    rw [C.visible domain (Tie.guarded hs sub),hs.visible sub]
    simp [Frame.visible,Ends.wrap,top,List.map_append]
  have outer : f.outer.left ∈ (f.pad I).left := by simp [Frame.pad,Frame.left,Ends.wrap]
  have gate : f.gate.left ∈ (f.pad I).right := by simp [Frame.pad,Frame.right,Ends.wrap]
  have no : f.gate.left ∉ (f.pad I).left := by
    have m : f.gate.left ∈ f.middle R := by simp [Frame.middle]
    obtain ⟨a,b⟩ := hs.c.fresh.absent m
    have ng : f.gate.left ∉ f.inner.wrap I.left := by
      intro h
      have key := List.mem_toFinset.mpr h
      rw [Ends.wrapped] at key
      exact (hs.b.fresh.absent (f.inner.mono ((Frame.members I).1.trans sub) key)).1 rfl
    simp [Frame.pad,Frame.left,Ends.wrap,a,b] at ng ⊢
    exact ng
  have l : top f.outer.left ∈ J.left := by
    apply List.mem_map.mpr
    exact ⟨_,outer,by simp [top,Tie.Coding.top,Tie.Coding.cell,Tie.key,Tie.leader,outer]⟩
  have r : top f.gate.left ∈ J.right := by
    apply List.mem_map.mpr
    exact ⟨_,gate,by simp [top,Tie.Coding.top,Tie.Coding.cell,Tie.key,Tie.leader,gate,no]⟩
  have one : top f.gate.left ∉ J.left :=
    fun m => Finset.disjoint_left.mp apart (List.mem_toFinset.mpr m) (List.mem_toFinset.mpr r)
  have two : top f.outer.left ∉ J.right :=
    fun m => Finset.disjoint_left.mp apart (List.mem_toFinset.mpr l) (List.mem_toFinset.mpr m)
  apply List.ne_nil_of_mem (a:=(top f.outer.left,top f.gate.left))
  rw [initialBridges_correct J ok]
  exact ⟨Publish.previous_of_cut shape,by simp [chooseSide,one,Inputs.side,two]⟩

/-- The outer and gate sentinels already force a mixed edge, even when
both public packets are empty. -/
theorem seed_geometry (I : Inputs) (legal : I.Legal) :
    ∀ᶠ t in levels, let J := painted t I ∅
      Padded I J ∧ Seeded J (404*(9+I.left.length+I.right.length)) ∧
      (hull I).map (TaggedPoint.eval t) = J.visible ∧ decode (hull I) = I.visible ∧
      (initialBridges J.left J.right).1 ≠ [] := by
  filter_upwards [padded legal ∅,initial I,seeded legal,supported I.points] with t pad eq seed sup
  obtain ⟨hs,C,hc⟩ := sup
  change painted t I ∅ = evaluated t I at eq
  refine ⟨pad,by rw [eq]; exact seed.1,by rw [eq]; exact seed.2.1,seed.2.2,?_⟩
  rw [eq,CertRefine.PerturbBridge.paint t I C hc]
  exact guard_bridge I legal hs (Finset.Subset.refl _) C

end DCH.Unified.Merger.DisjointCore
