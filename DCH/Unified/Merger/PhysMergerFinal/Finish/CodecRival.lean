module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.CodecWitness
import Mathlib.Tactic

/-! If the coordinate survives, its new visible copy is on the opposite lane and remains between the same two neighbors. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Finish.Codec
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreCreate DisjointCoreWindow SpineCore
open TieBookWrapper (Heap Row Split Mem Code Micro Name)
open FingerTree24Mut (Step)
open PerturbCmp Filter
open scoped Classical
set_option maxRecDepth 4096
set_option maxHeartbeats 800000
variable {h g f : Heap} {root i j : ℕ} {d : Bool} {l r v : Loc} {vs : List Loc}
  {s : Mem} {c : Cut} {x : Data} {pre tail xs ys : List Loc} {row : Row}
  {I : Inputs} {K : Finset Point} {u : Name} {enc : Bool}

open DisjointCoreFront SpineFront CutList
variable {b flip : Bool} {a : Anchors} {J : Inputs} {G : Finset Point}
  {lo hi : Loc} {pkt : List Point} {y : Data} {τ : Params}

open ArchivePath TaggedLane
variable {start : State} {owner : TaggedPoint → Word}

open DCH.JoinDelete.Physical (Directory)
open SymbolicApply
variable {D : Directory}

open Extract
variable {p : Point} {k : ℕ}

theorem rival (edit : PerturbedEdit I K b p pkt J G flip) (hit : p ∈ J.points) :
    p ∈ J.visible ∧ Tie.leader J G p = !b := by
  cases edit with
  | @replace H b p pkt legal flags op gone =>
    refine ⟨by rw [(op.retained_coordinate hit).2.1];exact op.exposed,?_⟩
    have ne : Tie.leader (I.replace b p pkt) (Tie.retire (Tie.prepare I H b p) b p) p ≠ b := by
      intro eq
      apply Tie.erased legal op gone
      have val := Tie.leader_mem (Tie.retire (Tie.prepare I H b p) b p) hit
      rwa [eq] at val
    exact Bool.eq_not_of_ne ne
  | @flip H b p legal flags visible left right win =>
    exact ⟨visible,flags.target (by cases b <;> assumption)⟩

theorem column {R : Finset Point} (C : Tie.Coding R) (sub : I.points ⊆ R)
    (legal : I.Legal) (old : p ∈ I.side b) {q : Point} (m : q ∈ (C.paint K I).side b) :
    (q.1 < (C.send (Tie.mark K b p)).1 → q.1 < (C.send (Tie.mark G (!b) p)).1) ∧
    ((C.send (Tie.mark K b p)).1 < q.1 → (C.send (Tie.mark G (!b) p)).1 < q.1) := by
  rw [C.side] at m
  obtain ⟨z,mz,rfl⟩ := List.mem_map.mp m
  have one := Tie.on_marks _ _ _ (Tie.on_mem K old)
  have two := Tie.on_marks _ _ _ (Tie.on_mem K mz)
  have mem : Tie.mark G (!b) p ∈ Tie.pool R := Tie.mem_pool.mpr (sub (Tie.side_in old))
  have u := Tie.within K sub one
  have v := Tie.within K sub two
  rcases lt_trichotomy z.1 p.1 with lt|eq|gt
  · exact ⟨fun _ => C.order _ v _ mem lt,fun h => (h.not_ge (C.order _ v _ u lt).le).elim⟩
  · have same := Tie.separate K legal _ one _ two eq (by simp)
    simp [Tie.Coding.cell,same]
  exact ⟨fun h => (h.not_ge (C.order _ u _ v gt).le).elim,fun _ => C.order _ mem _ v gt⟩

open TieBookWrapper (winner)
theorem bracket (edit : PerturbedEdit I K b p pkt J G flip)
    (hit : p ∈ J.points) :
    ∀ᶠ τ in levels, let A := PosState.painted τ I K
      let q := winner τ J G p
      q ∈ (PosState.painted τ J G).visible ∧ q ∈ (PosState.painted τ J G).side (!b) ∧
      ∀ z ∈ A.side b,
        (z.1 < (winner τ I K p).1 → z.1 < q.1) ∧
        ((winner τ I K p).1 < z.1 → q.1 < z.1) := by
  obtain ⟨vis,next⟩ := rival edit hit
  obtain ⟨shown,side,valid,_⟩ := edit.pivot
  have prior := Tie.visible_point shown
  have old : p ∈ I.side b := side ▸ Tie.leader_mem K prior
  filter_upwards [supported (I.points ∪ J.points),TieBookWrapper.paddedVisible J G]
    with τ support visible
  obtain ⟨hs,C,hc⟩ := support
  obtain ⟨l,r,_,_,eq⟩ := visible
  dsimp only
  refine ⟨by rw [eq];exact List.mem_append_left _ (List.mem_append_right _ (List.mem_map_of_mem vis)),?_,?_⟩
  · have member : p ∈ ((Tie.guards τ.1).pad J).side (!b) := by
      have present : p ∈ J.side (!b) := next ▸ Tie.leader_mem G hit
      have e := TieBookWrapper.padSides hs (Finset.mem_union_right I.points hit) J
      cases b
      · exact e.2.mpr present
      exact e.1.mpr present
    rw [PosState.painted_eq J G hc,C.side]
    simpa only [winner,Tie.key,Function.comp_apply,next,Tie.Coding.cell,hc] using
      (List.mem_map_of_mem (f:=C.cell G (!b)) member)
  have sub : I.points ⊆ I.points ∪ J.points := Finset.subset_union_left
  have member : p ∈ ((Tie.guards τ.1).pad I).side b := by
    have e := TieBookWrapper.padSides hs (sub prior) I
    cases b
    · exact e.1.mpr old
    exact e.2.mpr old
  rw [PosState.painted_eq I K hc]
  intro z mz
  simpa only [winner,Tie.key,Function.comp_apply,next,side,hc] using
    (column (G:=G) C (Tie.confined _ sub) (hs.legal sub valid) member mz)

end DCH.Unified.Merger.PhysMergerFinal.Finish.Codec
