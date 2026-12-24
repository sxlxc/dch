module
public import DCH.Unified.Merger.TwoPhaseEngine.Unified
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.TwoPhaseEngine
open PointerMachine HeapFrame DCH.Merger
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open TieBookWrapper (Heap Row Split Name)
open DCH.JoinDelete.Physical (Directory)
open PerturbCmp PhysMergerStep Historical Overlay Filter
open scoped Classical

variable {D : Directory} {r : ℕ} {I J : Inputs} {K G : Finset Point} {u : Name}
  {b flip : Bool} {p : Point} {xs : List Point} {f : Heap} {s : Opening.Mem} {τ : Params}
  {scan : ReachableScan D r I J K G u b flip p xs f s}

open Rim Tie

def VisibleSuccessor (A : Inputs) (v : Point) :=
  ∃ g, Adjacent (upperVertices A.right.toFinset) v g ∧ g ∈ upperVertices A.points

private theorem gate_right {F : Rim.Frame} {R : Finset Point} (hs : F.Suitable R)
    (sub : I.points ⊆ R) : F.gate.right ∉ (F.pad I).left := by
  intro m
  have west := List.mem_toFinset.mpr m
  rw [(Rim.Frame.sides _ _).1] at west
  have middle : F.gate.right ∈ F.middle R := Ends.mem.mpr (.inl rfl)
  obtain ⟨a,b⟩ := hs.c.fresh.absent middle
  have below : F.gate.right ∈ F.first R := by
    rcases Ends.mem.mp west with e|e|h
    · exact (b e).elim
    · exact (a e).elim
    exact F.inner.mono ((Rim.Frame.members I).1.trans sub) h
  exact (hs.b.fresh.absent below).2 rfl

private theorem next {A : Inputs} {a l g y : Point} (ok : A.Legal)
    (eq : A.right = [a,l,p,g,y]) : Adjacent (upperVertices A.right.toFinset) p g := by
  have chain : BaseChain A.right.toFinset A.right :=
    BaseChain.of_canonical (ok.side_canonical true)
  have c : BaseChain A.right.toFinset ([a,l] ++ p :: [g,y]) := by
    rw [← show A.right = [a,l] ++ p :: [g,y] from eq]
    exact chain
  exact (links_valid c).next_ok

private theorem coded {F : Rim.Frame} {R : Finset Point} (hs : F.Suitable R)
    (sub : I.points ⊆ R) (C : Coding (F.full R))
    (pad : TieBookWrapper.Padded I (C.paint K (F.pad I)))
    (edit : PerturbedEdit I K true p xs J G flip) (head : I.right = [p]) :
    VisibleSuccessor (C.paint K (F.pad I)) (C.send (Tie.key I K p)) := by
  obtain ⟨_,_,w⟩ := History.wings K edit.pivot.2.2.1 hs sub C
  refine ⟨_,?_,w.rightTop⟩
  have rm : F.gate.right ∈ (F.pad I).right := by
    simp [Rim.Frame.pad,Rim.Frame.right,Ends.wrap]
  have gate : C.top (F.pad I) K F.gate.right = C.cell K true F.gate.right := by
    simp [Coding.top,Tie.key,Tie.leader,gate_right hs sub,rm,Coding.cell]
  rw [gate]
  apply next (a:=C.cell K true F.hidden.left) (l:=C.cell K true F.gate.left)
    (y:=C.cell K true F.hidden.right) pad.legal
  simp [Coding.paint,Rim.Frame.pad,Rim.Frame.right,Ends.wrap,head,Tie.key,
    edit.pivot.2.1,Coding.cell]

theorem visible_successor (edit : PerturbedEdit I K true p xs J G flip) (head : I.right = [p]) :
    ∀ᶠ τ in levels, VisibleSuccessor (painted τ I K) (TieBookWrapper.winner τ I K p) := by
  filter_upwards [supported I.points,TieBookWrapper.padded edit.pivot.2.2.1 K] with τ sup pad
  obtain ⟨hs,C,hc⟩ := sup
  unfold painted at *
  rw [PosState.painted_eq I K hc] at pad ⊢
  have h := coded hs (Finset.Subset.refl _) C pad edit head
  rw [hc] at h
  exact h

end DCH.Unified.Merger.TwoPhaseEngine
