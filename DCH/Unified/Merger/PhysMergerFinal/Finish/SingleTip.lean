module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.Detect
import Mathlib.Tactic

/-! The two inspected registers can report at most one definition.
Distinct chords have disjoint closed extents and an ordered chord has
different endpoints. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Finish
open PointerMachine HeapFrame DCH.Merger
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open TieBookWrapper (Heap Name)
open PerturbCmp PhysMergerStep Overlay Filter ColumnRay MergerBands TwoPhaseEngine
open scoped Classical
open Start
variable {root : ℕ} {I J : Inputs} {K G : Finset Point} {u : Name} {b flip : Bool}
  {p : Point} {xs : List Point} {h f : Heap} {s out : Memory} {t : CursorMem}
  {w : Work root I J K G u b flip p xs h f s out} {z : SiteData}
  {east : Bool} {value : Word}


namespace Tip

variable {c q : Cut} {west right : Register} {i : ℕ}

theorem single (w : Work root I J K G u b flip p xs h f s out)
    (old : Chords w.x b)
    (mc : c ∈ suspect w false) (left : AtTip w false c)
    (mq : q ∈ suspect w true) (right : AtTip w true q) :
    False := by
  obtain ⟨_,_,_,live,_⟩ := (before w).physical
  have logic := (before w).logical
  obtain ⟨τ,cert,pad⟩ := (logic.cert.and (TieBookWrapper.padded logic.legal K)).exists
  have dir := cert.directions b
  obtain ⟨k,ek,mk⟩ := cut_eval dir (suspect_mem mc)
  obtain ⟨j,ej,mj⟩ := cut_eval dir (suspect_mem mq)
  obtain ⟨_,r,l₀,r₀⟩ := cut_vertices live.graph dir pad.legal old (suspect_mem mc) ek
  obtain ⟨l,_,l₁,r₁⟩ := cut_vertices live.graph dir pad.legal old (suspect_mem mq) ej
  have common : k.right = j.left := by
    change c.right.point = _ at left
    change q.left.point = _ at right
    rw [r,l,Loc.eval,Loc.eval,left,right]
  have diff : k ≠ j := by
    rintro rfl
    exact k.ordered.ne (congrArg Prod.fst common.symm)
  refine Set.disjoint_left.mp (dir.apart mk mj diff) (show k.right.1 ∈ _ from ?_) ?_
  · dsimp only
    rw [k.extent_of_vertices l₀ r₀]
    exact ⟨k.ordered.le,le_rfl⟩
  dsimp only
  rw [j.extent_of_vertices l₁ r₁,common]
  exact ⟨le_rfl,j.ordered.le⟩

def picked (west right : Register) : List ℕ :=
  match west 5, right 5 with
  | .ptr i, _ => [i]
  | _, .ptr j => [j]
  | _, _ => []

theorem small (west right : Register) : (picked west right).length ≤ 1 := by
  unfold picked
  split <;> simp

theorem Seen.picked_iff (seen : Seen w west right) (old : Chords w.x b) :
    i ∈ picked west right ↔ west 5 = .ptr i ∨ right 5 = .ptr i := by
  rcases (seen false).1 with l|⟨j,l⟩
  · rcases (seen true).1 with r|⟨j,r⟩
    · change west 5 = .nil at l
      change right 5 = .nil at r
      simp [picked,l,r]
    change west 5 = .nil at l
    change right 5 = .ptr j at r
    simp [picked,l,r,eq_comm]
  rcases (seen true).1 with r|⟨k,r⟩
  · change west 5 = .ptr j at l
    change right 5 = .nil at r
    simp [picked,l,r,eq_comm]
  obtain ⟨c,mc,tc,_⟩ := ((seen false).2 j).mp l
  obtain ⟨q,mq,tq,_⟩ := ((seen true).2 k).mp r
  exact (single w old mc tc mq tq).elim

theorem Seen.exact (seen : Seen w west right) (old : Chords w.x b)
    (edit : PerturbedEdit I K b p xs J G flip) :
    i ∈ picked west right ↔ ∃ c ∈ w.x.cuts b, c.addr = i ∧ ¬ Avoids w.a.pivot.point c.symbolic := by
  rw [seen.picked_iff old]
  constructor
  · rintro (l|r)
    · obtain ⟨c,mc,tip,eq⟩ := ((seen false).2 i).mp l
      exact ⟨c,suspect_mem mc,eq,fun no => no.2 tip⟩
    obtain ⟨c,mc,tip,eq⟩ := ((seen true).2 i).mp r
    exact ⟨c,suspect_mem mc,eq,fun no => no.1 tip⟩
  rintro ⟨c,mc,rfl,bad⟩
  obtain ⟨_,d,hit,tip⟩ := neighbor edit old mc bad
  have res := ((seen d).2 c.addr).mpr ⟨c,hit,tip,rfl⟩
  cases d
  · exact Or.inl res
  exact Or.inr res

theorem Seen.subset (seen : Seen w west right) (old : Chords w.x b)
    (edit : PerturbedEdit I K b p xs J G flip) {cs : List Cut} :
    Collected w cs ↔ picked west right ⊆ cs.map Cut.addr := by
  constructor
  · intro found i mem
    obtain ⟨c,mc,rfl,bad⟩ := (seen.exact old edit).mp mem
    obtain ⟨clear,d,hit,tip⟩ := neighbor edit old mc bad
    exact found clear d _ hit tip
  intro sub
  exact seen.collected (fun _ l => sub ((seen.picked_iff old).mpr (.inl l)))
    (fun _ r => sub ((seen.picked_iff old).mpr (.inr r)))

end Tip
end DCH.Unified.Merger.PhysMergerFinal.Finish
