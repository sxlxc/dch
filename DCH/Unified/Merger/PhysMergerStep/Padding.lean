module
public import DCH.Unified.Merger.PhysMergerStep.Alternation
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerStep
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront PerturbCmp DisjointCoreWindow
open TieBookWrapper (Heap Row Split Name volume)
open scoped Classical
open Overlay Historical DisjointCoreTwoPhase Filter
open DisjointCoreWindow.History (Guarded)

open Rim Tie Set

structure Alternates (A : Inputs) (pivot : Point) : Prop where
  witness : ∃ gate inner, Adjacent (upperVertices A.right.toFinset) gate pivot ∧
    gate ∈ upperVertices A.points ∧ inner ∈ upperVertices A.points ∧
    inner ∈ A.left.toFinset ∧ inner.1 ∈ Ioo gate.1 pivot.1

variable {I J : Inputs} {K G : Finset Point} {p : Point} {xs tail : List Point} {flip : Bool}

private theorem after_gate {A : Inputs} {a g : Point} {ys : List Point} (ok : A.Legal)
    (eq : A.right = a :: g :: p :: ys) : Adjacent (upperVertices A.right.toFinset) g p := by
  have chain : BaseChain A.right.toFinset A.right :=
    BaseChain.of_canonical (ok.side_canonical true)
  have c : BaseChain A.right.toFinset ([a,g] ++ p :: ys) := by
    rw [← show A.right = [a,g] ++ p :: ys from eq];exact chain
  exact (links_valid c).prev_ok

private theorem between_lanes {B : Inputs} {g z v : Point}
    (ok : B.Legal) (edge : Adjacent (upperVertices B.right.toFinset) g v)
    (west : g ∈ upperVertices B.points) (top : z ∈ upperVertices B.points)
    (gz : g.1 < z.1) (zv : z.1 < v.1) : Alternates B v := by
  have left : z ∈ B.left.toFinset := by
    rcases Finset.mem_union.mp (upperVertices_subset _ top) with m|m
    · exact m
    have chain := BaseChain.of_canonical (ok.side_canonical true)
    exact (zv.not_ge (edge.2.2.2 _ ((chain.vertices z).mp (List.mem_toFinset.mp m)) gz)).elim
  exact ⟨g,z,edge,west,top,left,gz,zv⟩

private theorem coded_edge {f : Rim.Frame} {R : Finset Point} (hs : f.Suitable R)
    (sub : I.points ⊆ R)
    (C : Coding (f.full R)) (pad : TieBookWrapper.Padded I (C.paint K (f.pad I)))
    (edit : PerturbedEdit I K true p xs J G flip) (head : I.right = p :: tail) :
    Adjacent (upperVertices (C.paint K (f.pad I)).right.toFinset)
      (C.top (f.pad I) K f.gate.left) (C.send (Tie.key I K p)) := by
  let A := f.pad I
  let B := C.paint K A
  let g := C.top A K f.gate.left
  let v := C.send (Tie.key I K p)
  have gate : g = C.cell K true f.gate.left := by
    have rm : f.gate.left ∈ A.right := by simp [A,Rim.Frame.pad,Rim.Frame.right,Ends.wrap]
    have lm : f.gate.left ∉ A.left := by
      intro hit
      have west := List.mem_toFinset.mpr hit
      rw [(Rim.Frame.sides _ _).1] at west
      have middle : f.gate.left ∈ f.middle R := Ends.mem.mpr (.inr (.inl rfl))
      obtain ⟨a,b⟩ := hs.c.fresh.absent middle
      have below : f.gate.left ∈ f.first R := by
        rcases Ends.mem.mp west with e|e|h
        · exact (b e).elim
        · exact (a e).elim
        exact f.inner.mono ((Rim.Frame.members I).1.trans sub) h
      exact (hs.b.fresh.absent below).1 rfl
    simp [g,Coding.top,Tie.key,Tie.leader,lm,rm,Coding.cell]
  have edge : Adjacent (upperVertices B.right.toFinset) g v := by
    rw [gate]
    apply after_gate (a:=C.cell K true f.hidden.left)
      (ys:=(tail ++ [f.gate.right,f.hidden.right]).map (C.cell K true)) pad.legal
    simp [Coding.paint,Rim.Frame.pad,Rim.Frame.right,Ends.wrap,head,v,Tie.key,
      edit.pivot.2.1,Coding.cell]
  exact edge

private theorem coded_alternates {f : Rim.Frame} {R : Finset Point} (hs : f.Suitable R)
    (sub : I.points ⊆ R)
    (C : Coding (f.full R)) (pad : TieBookWrapper.Padded I (C.paint K (f.pad I)))
    (edit : PerturbedEdit I K true p xs J G flip) (head : I.right = p :: tail) :
    Alternates (C.paint K (f.pad I)) (C.send (Tie.key I K p)) := by
  let A := f.pad I
  let B := C.paint K A
  let g := C.top A K f.gate.left
  let z := C.top A K f.inner.left
  let v := C.send (Tie.key I K p)
  have dom := Tie.confined f (I:=I) sub
  have mp := sub (Tie.visible_point edit.pivot.1)
  obtain ⟨_,_,w⟩ := History.wings K edit.pivot.2.2.1 hs sub C
  have mz : f.inner.left ∈ A.visible := by
    rw [show A.visible = _ from hs.visible sub]
    simp [Rim.Frame.visible,Ends.wrap]
  have top : z ∈ upperVertices B.points := by
    rw [←mem_upperChain]
    change z ∈ (C.paint K A).visible
    rw [C.visible dom (Tie.guarded hs sub)]
    exact List.mem_map_of_mem (f:=C.top A K) mz
  have gl : Tie.key A K f.gate.left ∈ pool (f.full R) :=
    mem_pool.mpr (dom (upperVertices_subset _ (hs.wings (I:=I) sub).leftTop))
  have zm : Tie.key A K f.inner.left ∈ pool (f.full R) :=
    mem_pool.mpr (dom (Tie.visible_point mz))
  have vm : Tie.key I K p ∈ pool (f.full R) :=
    mem_pool.mpr (f.hidden.ext _ (f.outer.ext _ (f.gate.ext _ (f.inner.ext _ mp))))
  have gz : g.1 < z.1 := C.order (Tie.key A K f.gate.left) gl (Tie.key A K f.inner.left) zm
    (hs.b.before f.inner.left (Ends.mem.mpr (.inr (.inl rfl))))
  have zv : z.1 < v.1 := C.order (Tie.key A K f.inner.left) zm (Tie.key I K p) vm (hs.a.before p mp)
  exact between_lanes pad.legal (coded_edge hs sub C pad edit head) w.leftTop top gz zv

theorem padding_alternates (edit : PerturbedEdit I K true p xs J G flip)
    (head : I.right = p :: tail) :
    ∀ᶠ τ in levels, Alternates (painted τ I K) (TieBookWrapper.winner τ I K p) := by
  filter_upwards [supported I.points,TieBookWrapper.padded edit.pivot.2.2.1 K] with τ sup pad
  obtain ⟨hs,C,hc⟩ := sup
  unfold painted at *
  rw [PosState.painted_eq I K hc] at pad ⊢
  have alt := coded_alternates hs (Finset.Subset.refl _) C pad edit head
  rw [hc] at alt
  exact alt

end DCH.Unified.Merger.PhysMergerStep
