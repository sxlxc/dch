module

public import DCH.Merger.Machine.ScanPivotDynamicExtensionRange
public import DCH.Splitter.ProbeDynamicTransfer
import Mathlib.Tactic

/-! Only the incoming packet is counted and traversed. The old root survives as a finger tree with an insertion at one end. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace.Direct.Junction
open OracleArray Overlay Historical
open scoped Classical


namespace Gaps
open OracleArray.ProbeTree.Junction.Dynamic
variable {T V : Finset Point} {v : SpliceView} {s : Slice (SiteInput V)}
  {tab : CandidateTable T} {A : Type} {l r add : List A} {z : A} {x : ℝ}
  {tree : Tower A 0} {d : Bool}

def extendTree (d : Bool) (tree : Tower A 0) (packet : List A) (fresh : List Point) (x : ℝ) :=
  let t := if d then
      prepend (packet.drop (packet.length - fresh.countP (fun y => decide (x≤y.1)))) tree
    else append tree (packet.take (fresh.countP (fun y => decide (y.1≤x))))
  (t.1,t.2+2*fresh.length+3*packet.length+3)

theorem extend_tree (base : if d then s.first=l.length+1 ∧ s.size≤r.length else s.past=l.length)
    (packet : add.length=v.fresh.length)
    (end_ : l.length+add.length+r.length=tab.data.size)
    (old : items tree=((l++z::r).drop s.first).take s.size) :
    let next := extendTree d tree add v.fresh x
    let full := v.extensionSlice d tab s.first s.past x
    items next.1=((l++add++r).drop full.first).take full.size ∧
    next.2+bank next.1≤bank tree+11*v.fresh.length+6 := by
  dsimp only
  cases d
  · have pos : s.past=l.length := base
    rw [extend_left (z:=z) pos packet end_ x]
    obtain ⟨eq,bill⟩ := append_spec tree (add.take (v.fresh.countP (fun y => decide (y.1≤x))))
    simp only [extendTree,Bool.false_eq_true,↓reduceIte,eq,old,true_and]
    rw [List.length_take] at bill
    omega
  · have pos : s.first=l.length+1 ∧ s.size≤r.length := base
    rw [extend_right (z:=z) pos.1 pos.2 packet end_ x]
    obtain ⟨eq,bill⟩ := prepend_spec
      (add.drop (add.length - v.fresh.countP (fun y => decide (x≤y.1)))) tree
    simp only [extendTree,↓reduceIte,eq,old,true_and]
    rw [List.length_drop] at bill
    omega

end Gaps

end DCH.Merger.Physical.PaperReplace.Direct.Junction
