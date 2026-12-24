module
public import DCH.Unified.Merger.DisjointCoreFront.Edit
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreFront
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore
open TieBookWrapper (Heap Row leftRead rightRead)
open scoped Classical

open PerturbCmp
open CertRefine.PerturbBridge (guardPt wrap)
open InitLane (inner outer)

variable {I J : Inputs} {K G : Finset Point} {p : Point} {b low : Bool} {xs : List Point}

private theorem away {ys : List Point} (no : p ∉ ys)
    (same : ∀ q, q ≠ p → (q ∈ K ↔ q ∈ G)) :
    ys.map (real K b) = ys.map (real G b) := by
  apply List.map_congr_left
  intro q m
  simp only [real,same q (fun e => no (e ▸ m))]

def body (I : Inputs) (K : Finset Point) (b : Bool) := (I.side b).map (real K b)

theorem PerturbedEdit.body_splice (e : PerturbedEdit I K b p xs J G low) :
    body I K (!b) = body J G (!b) ∧
    ∃ l r, body I K b = l ++ real K b p :: r ∧
      body J G b = l ++ packet low b xs ++ r := by
  cases e with
  | @replace H side q ys legal flags edit gone =>
    let A := Tie.prepare I H b p
    let B := Tie.retire A b p
    obtain ⟨l,r,cut⟩ := Tie.split legal edit gone
    have same (y : Point) (ne : y ≠ p) : y ∈ A ↔ y ∈ B := (Tie.retire_other ne).symm
    have fresh : xs.map (real B b) = packet false b xs := by
      unfold packet
      apply List.map_congr_left
      intro y m
      by_cases right : b = true
      · simp [real,right]
      have no : y ∉ B := by
        rw [← same y (fun e => gone (e ▸ m))]
        intro hit
        exact cut.fresh y m (by simpa [Inputs.side,right] using flags.in_left edit.present _ hit)
      simp [real,no]
    constructor
    · unfold body
      rw [Solo.other_after]
      cases b <;> simp [Tie.retire,real]
    refine ⟨l.map (real A b),r.map (real A b),?_,?_⟩
    · rw [body,cut.old,List.map_append,List.map_cons]
    change body _ B b = _
    rw [body,cut.after,List.map_append,List.map_append,fresh,away cut.left same,away cut.right same]
  | flip legal flags _ left right win =>
    obtain rfl := win.symm.trans (TieBookWrapper.sharedLeader flags left right).1
    obtain ⟨l,r,cut⟩ := List.append_of_mem left
    have order := (BaseChain.of_canonical legal.1).increasing
    rw [cut] at order
    have ml : p ∉ l := fun m => ((List.pairwise_append.mp order).2.2 _ m p List.mem_cons_self).false
    have mr : p ∉ r := fun m =>
      ((List.pairwise_cons.mp (List.pairwise_append.mp order).2.1).1 p m).false
    have same (y : Point) (ne : y ≠ p) : y ∈ K ↔ y ∈ Tie.prepare I K true p :=
      (Tie.prepare_other ne).symm
    refine ⟨by simp [body,real],l.map (real K false),r.map (real K false),?_,?_⟩
    · simp [body,Inputs.side,cut]
    change I.left.map (real (Tie.prepare I K true p) false) = _
    rw [cut,List.map_append,List.map_cons,away ml same,away mr same]
    simp [packet,real,Tie.prepare,win]

private theorem wrapped (I : Inputs) (K : Finset Point) (b : Bool) :
    source I K b = [guardPt (outer b) false,guardPt (inner b) false] ++
      body I K b ++ [guardPt (inner b) true,guardPt (outer b) true] := by
  cases b <;> simp [source,body,wrap,InitLane.inner,outer,Inputs.side]

theorem PerturbedEdit.sources (e : PerturbedEdit I K b p xs J G low) :
    source I K (!b) = source J G (!b) ∧
    ∃ l r : List TaggedPoint, 2 ≤ l.length ∧ 2 ≤ r.length ∧
      source I K b = l ++ real K b p :: r ∧ source J G b = l ++ packet low b xs ++ r := by
  obtain ⟨same,l,r,old,new⟩ := e.body_splice
  refine ⟨by rw [wrapped,wrapped,same],
    [guardPt (outer b) false,guardPt (inner b) false] ++ l,
    r ++ [guardPt (inner b) true,guardPt (outer b) true],by simp,by simp,?_,?_⟩
  · simp [wrapped,old]
  simp [wrapped,new]

end DCH.Unified.Merger.DisjointCoreFront
