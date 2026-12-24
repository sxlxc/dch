module

public import DCH.Merger.ReestablishLeaves
import Mathlib.Tactic

/-! Transfer potential from the special joined splitter to the exact
two inclusive payload slices used by normal refinement. Suspension keeps
the joined three-block potential until the next actual query. -/

@[expose] public section
noncomputable section
namespace DCH.Merger
open Overlay TreeSplitter OracleArray
variable {V S T : Finset Point} {K : Finset Shortcut} {table : CandidateTable V}
local notation "End" => SiteEnd V S K

theorem OpenBoundary.join_charge {a b c d : End} {left : Archived table a b} {right : Archived table c d}
    (lo : OpenBoundary left) (hi : OpenBoundary right) (fresh : List ℝ)
    (colors : ProtectedColoring (lo.block.items++fresh++hi.block.items).length)
    (shrinks : (TreeSplitter.join lo.block hi.block fresh).colors.Shrinks colors)
    (full : Slice (SiteInput T)) (size : full.size=(lo.block.items++fresh++hi.block.items).length) :
    let query := ((SplitterJoin.join lo.block.ends hi.block.ends fresh).split colors shrinks).val
    let cost := query.inspections+query.transfers
    let limit := sliceCredit left.saved.rows+sliceCredit right.saved.rows+10*fresh.length+10
    match query.reply with
    | .suspended later => cost+SplitterJoin.blockPotential later.blocks+4*full.size+4≤limit
    | .split L x R =>
      ∃ (i : ℕ) (inside : i<full.size), L.size=i+1 ∧ L.tree.items.getLast?=some x ∧ R.tree.items.head?=some x ∧
        cost+sliceCredit (full.left (i+1) inside)+sliceCredit (full.right (i+1) inside)≤limit := by
  let state := SplitterJoin.join lo.block.ends hi.block.ends fresh
  let q := (state.split colors shrinks).val
  have data := (state.split colors shrinks).property.1
  have paid := SplitterJoin.split_potential state colors shrinks
  change q.inspections+q.transfers+SplitterJoin.replyPotential q.reply≤
    SplitArray.potential lo.block.ends.size+SplitArray.potential hi.block.ends.size+6*fresh.length+6 at paid
  change q.reply.Correct colors at data
  have len : full.size=lo.block.ends.size+fresh.length+hi.block.ends.size := by
    rw [lo.block.ends.size_ok,hi.block.ends.size_ok,size,List.length_append,List.length_append]
    rfl
  dsimp only
  change match q.reply with | .suspended _ => _ | .split .. => _
  cases result : q.reply with
  | suspended later =>
    rw [result] at paid
    simp only [SplitterJoin.replyPotential] at paid
    change q.inspections + q.transfers + SplitterJoin.blockPotential later.blocks + 4*full.size+4 ≤ _
    rw [lo.size,hi.size] at len paid
    unfold sliceCredit Slice.credit
    omega
  | split L x R =>
    rw [result] at paid data
    obtain ⟨i,ok,P,Q,word,where_,leftRows,rightRows⟩ := data
    have sizeL := L.size_ok.trans (congrArg List.length leftRows)
    have sizeR := R.size_ok.trans (congrArg List.length rightRows)
    rw [List.length_append,List.length_singleton] at sizeL
    rw [List.length_cons] at sizeR
    have total := size.trans (congrArg List.length word)
    simp only [List.length_append,List.length_cons] at total
    have inside : P.length<full.size := by omega
    have bounds := full.order
    have l : (full.left (P.length+1) inside).size=L.size := by
      dsimp [Slice.left,Slice.sub,Slice.size]; omega
    have r : (full.right (P.length+1) inside).size=R.size := by
      dsimp [Slice.right,Slice.sub,Slice.size] at total ⊢
      omega
    refine ⟨P.length,inside,sizeL,by simp [leftRows],by simp [rightRows],?_⟩
    simp only [SplitterJoin.replyPotential] at paid
    change q.inspections + q.transfers + sliceCredit (full.left (P.length+1) inside) + sliceCredit (full.right (P.length+1) inside) ≤ _
    rw [lo.size,hi.size] at paid len
    simp only [sliceCredit,Slice.credit,l,r]
    omega

end DCH.Merger
