module
public import DCH.Unified.Merger.TwoPhaseEngine.ReleasePair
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


open ColumnRay SymbolicApply FingerTree24Mut DCH.Unified.JoinDelete

def saveSign : Step R_tp 10 := .copy (port 14) (high 14)

def verticalAdvance : Machine := .seq (port 27) testVerticalRoutine
  (.seq (port 27) (saveSign.toRoutine (port 27)) (releaseArm 0 29))

variable {τ : Params} {v : ColumnRay.Window} {a b w : Loc} {U : Finset Point}
  {s : State} {phi : ℕ} {o f : Heap}

/-- The left interval is consumed, the right tree remains live for the
next boundary, and bank slot 14 holds the strict roof comparison. -/
theorem verticalAdvance_runs (input : ColumnRay.Input (low s) v w phi o f)
    (h : Brackets τ v w) (cover : Cover f v a b) (ta : TaggedPointRow f a.cache a.point)
    (tb : TaggedPointRow f b.cache b.point)
    (edge : (⟨a.eval τ,b.eval τ⟩ : Overlay.Edge) ∈ edges (UpperChain U))
    (lt : (a.eval τ).1 < (b.eval τ).1)
    (span : (w.eval τ).1 ∈ Set.Icc (a.eval τ).1 (b.eval τ).1)
    (sign : Perturb.HasSign (decidePred polyOrient ![a.point,b.point,w.point])
      (orientReal (a.eval τ) (b.eval τ) (w.eval τ)))
    (ne : (w.eval τ).2 ≠ roof (UpperChain U) (w.eval τ).1) :
    ∃ t r z k, verticalAdvance.Runs s t k (splitPeak v f) ∧
      Hardware.Audited verticalAdvance s t k (splitPeak v f) ∧ Split t.heap r f ∧
      ColumnTree (bankRegs t 2) (bankRegs t 28) (bankRegs t 30) v.right z r ∧
      (bankRegs t 14 = .nil ↔ (w.eval τ).2 < roof (UpperChain U) (w.eval τ).1) ∧
      (bankRegs t 14 = .scalar 1 ↔ roof (UpperChain U) (w.eval τ).1 < (w.eval τ).2) ∧
      k + reserve v.right.length z ≤ reserve v.all.length phi + C_col_split +
        29 + aboveCode.cost + C_col_free*(1+v.left.length) := by
  obtain ⟨u,l,r,q,z,k,test,heap,dl,df,pair,cost,below,above,_⟩ :=
    testVerticalRoutine_runs input h cover ta tb edge lt span sign ne
  let y := u.put (high 14) ((low u).reg 14)
  have copy : (saveSign.toRoutine (port 27)).Runs u y 1 u.size := (Step.sound _ _ rfl).1
  have savedSign : bankRegs y 14 = (low u).reg 14 := Function.update_self ..
  have bank (i : Fin 32) (d : i.val ≠ 14) : bankRegs y i = bankRegs u i :=
    Function.update_of_ne (Fusion.slots_ne (i:=laneReg i) (j:=laneReg 14) d) ..
  have left : ColumnTree (bankRegs y 0) (bankRegs y 29) (bankRegs y 31) v.left q l := by
    rw [bank 0 (by decide),bank 29 (by decide),bank 31 (by decide)]
    exact pair.left
  obtain ⟨lf,rf⟩ := rows_disjoint_union_left.mp df
  obtain ⟨t,free,hp,keep⟩ := releaseArm_runs left
    ⟨heap.trans Finmap.union_assoc,rows_disjoint_union_right.mpr ⟨dl,lf⟩⟩
  have go := (Routine.seq_runs (port 27) test (Routine.seq_runs (port 27) copy free)).mono
    le_rfl (max_le le_rfl (max_le test.output_size test.output_size))
  have eq : bankRegs t = bankRegs y := funext fun _ => congrFun keep _
  refine ⟨t,r,z,_,go,Hardware.audited go,⟨hp,rf⟩,?_⟩
  rw [eq,bank 2 (by decide),bank 28 (by decide),bank 30 (by decide),savedSign]
  exact ⟨pair.right,below,above,by omega⟩

end DCH.Unified.Merger.TwoPhaseEngine
