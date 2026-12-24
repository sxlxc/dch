module
public import DCH.Unified.Merger.DisjointCoreWindow.LiveNames
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreWindow
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront
open TieBookWrapper (Heap Row Split Name volume)
open DCH.JoinDelete.Physical (Directory)
open FingerTree24Mut (Step)
open InitLane (Wide)
open scoped Classical

open ArchivePath

variable {D : Directory} {r cost : ℕ} {I J : Inputs} {K G : Finset Point} {u : Name}
  {b flip : Bool} {p : Point} {xs : List Point} {h f : Heap} {t : Store R_win 10}
  {pkt : Word} {x : Data} {a : Anchors} {lo hi : Loc}

def patchName (I : Inputs) (u : Name) (flip : Bool) (vs : List Loc) : Name :=
  if flip then u else fun q =>
    if q ∈ I.visible then u q else
    if m : ∃ v ∈ vs, v.point.pt = q then m.choose.addr else u q

structure LaneNames (I J : Inputs) (G : Finset Point) (b flip : Bool) (p : Point)
    (xs : List Point) (u u' : Name) (x : Data) (a : Anchors) (lo hi : Loc) (heap : Heap) : Prop where
  survivor : ∀ q ∈ I.visible, q ≠ p → u' q = u q ∧ u' q ∈ heap
  lowered : flip = true → u' = u
  other : (x.lane (!b)).map Loc.point = source J G (!b)
  edit : ∃ pre post vs, x.lane b = pre ++ lo :: a.pivot :: hi :: post ∧
    vs.map Loc.point = packet flip b xs ∧ (∀ v ∈ vs, v.addr ∈ heap) ∧
    ((pre ++ [lo]) ++ vs ++ hi :: post).map Loc.point = source J G b ∧
    (∀ q ∈ xs, q ∉ I.visible → ∃ v ∈ vs, v.point.pt = q ∧ u' q = v.addr) ∧
    (flip = true → vs = [lowerLoc a.pivot])

theorem SplicedWindow.names
    (out : SplicedWindow D r I K u cost b p xs J G flip pkt h f x a lo hi t)
    (edit : PerturbedEdit I K b p xs J G flip) :
    ∃ u', LaneNames I J G b flip p xs u u' x a lo hi t.heap := by
  obtain ⟨vs,pts,mem,lower⟩ := out.packetRows
  obtain ⟨l,r,span,cur⟩ := out.plan.current
  refine ⟨patchName I u flip vs,?_,by intro yes;rw [patchName,ite_eq_left yes],out.plan.other,
    l,r,vs,span,pts,mem,cur _ pts,?_,lower⟩
  · intro q mq ne
    obtain ⟨v,_,_,eq,keep⟩ := out.survivors q mq ne
    have same : patchName I u flip vs q = u q := by cases flip <;> simp [patchName,mq]
    exact ⟨same,by rw [same,← eq];exact keep.1⟩
  intro q mq fresh
  cases flip
  · have hit : real ∅ b q ∈ vs.map Loc.point := by
      rw [pts]
      exact List.mem_map_of_mem mq
    obtain ⟨v,mv,pt⟩ := List.mem_map.mp hit
    have m : ∃ v ∈ vs, v.point.pt = q := ⟨v,mv,by rw [pt];rfl⟩
    exact ⟨m.choose,m.choose_spec.1,m.choose_spec.2,by simp [patchName,fresh,m]⟩
  have mp := edit.pivot.1
  cases edit
  exact False.elim (fresh ((List.mem_singleton.mp mq).symm ▸ mp))

def C_splice : ℕ := 2187

theorem splice_budget (n : ℕ) : 2187 + 96*n ≤ C_splice * (1+n) ∧
    12 + 4*n ≤ C_splice * (1+n) := by unfold C_splice; omega

end DCH.Unified.Merger.DisjointCoreWindow
