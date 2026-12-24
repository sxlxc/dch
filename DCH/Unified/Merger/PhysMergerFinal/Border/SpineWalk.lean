module
public import DCH.Unified.Merger.PhysMergerFinal.Border.ArchiveWalk
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Border
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront DisjointCoreWindow PerturbCmp Filter
open SpineCore SpineCore.Init SpineCore.Init.Axis SpineCore.Init.Cross TwoPhaseEngine
open scoped Classical
set_option maxRecDepth 4096
set_option maxHeartbeats 800000
namespace Sequence
variable {x y : Data} {τ : Params} {I A : Inputs} {c : Columns}
  {d e f : Bool} {a b : ℝ} {z : SiteData} {us vs xs ys zs : List SiteData}
  {rows : List (Bool × SiteData)}

theorem read_trail {n : ℕ} (p : Trail c d a b xs ys) (fuel : xs.length + ys.length ≤ n) :
    ∃ e, Walk d (interleave n xs ys) e := by
  induction p generalizing n with
  | done => cases n <;> exact ⟨_,.nil _⟩
  | @step d a b us vs z pol lo lt tail ih =>
    cases n with
    | zero => simp at fuel
    | succ n =>
      rw [List.length_cons] at fuel
      have sub : (SpineCore.Init.turn z us vs).1.length + (SpineCore.Init.turn z us vs).2.length ≤ n := by
        unfold SpineCore.Init.turn
        split <;> simp only <;> omega
      obtain ⟨e,walk⟩ := ih sub
      refine ⟨e,.cons pol ?_⟩
      by_cases k : z.hi.kind = .equality <;> simpa [switch,SpineCore.Init.turn,k] using walk

theorem path (m : Model τ A I x c) :
    (∃ e, Walk false (spine x) e) ∧ (∀ d, History.plain x d = lane d (spine x)) := by
  obtain ⟨p⟩ := m.strip false
  obtain ⟨a,b,nest⟩ := m.nest
  obtain ⟨ps,eq,rows⟩ := History.realize (m.cert.directions false).archive
    (m.pad.legal.side_canonical true)
  obtain ⟨qs,eq',rows'⟩ := History.realize (m.cert.directions true).archive
    (m.pad.legal.side_canonical false)
  have w := p.strip
  have rev := p.reverseRange
  rw [←w.lo,←w.hi] at rev
  have pol (d) (v) (h : v ∈ History.plain x d) :=
    (m.cert.directions d).polarity _ (Data.mem_serial.mp (List.mem_filter.mp h).1)
  have path := alternate w.toGeometry w.lo w.hi (Axis.first nest w p.range) w.width.le
    (History.ranges w.toGeometry p.range eq) (History.ranges w.flip.toGeometry rev eq')
    (onLane rows (pol false) (m.shape.bounds true)) (onLane rows' (pol true) (m.shape.bounds false))
  have fuel : (History.plain x false).length + (History.plain x true).length ≤ x.both.length := by
    rw [Data.both,List.length_append,←(x.serial_perm false).length_eq,←(x.serial_perm true).length_eq]
    exact Nat.add_le_add (List.length_filter_le ..) (List.length_filter_le ..)
  obtain ⟨_,one,two⟩ := path.exact_ fuel
  refine ⟨read_trail path fuel,?_⟩
  rintro (_|_)
  · exact one.symm
  exact two.symm

end Sequence

end DCH.Unified.Merger.PhysMergerFinal.Border
