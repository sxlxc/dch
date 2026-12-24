module

public import DCH.Merger.Machine.ScanPivotNativeHostMirrorCoreReuseEntry
public import DCH.Merger.Machine.ScanPivotJoinSlice
public import DCH.Merger.Machine.SharedPartnerWrite
import Mathlib.Tactic

/-! Division-free shadow test on two ordinary source payloads and one positively scaled ray exit. The second input can be either neighbor. The zero-run case matches the abstract total division convention. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace.ClippedLookup.Bands
open PointerMachine FingerTree.Code BridgeCode SourceSplice Overlay ApplyShortcuts SpliceView SharedHandle SharedHandle.Alignment SharedHandle.Creation
open scoped Classical

namespace Shadow
open HullScan EqualityIndex Direct.Junction

def ordinary (p : Point) : HPoint := ⟨p.1,p.2,1⟩
def collinear : E := diff (.var 7) (prod (.var 1) (.var 8))
def runX : E := diff (.var 3) (.var 0)
def score : E := prod (diff (prod collinear runX)
  (prod (diff (.var 4) (.var 1)) (diff (.var 6) (prod (.var 0) (.var 8))))) runX
def below (p q r : Point) := p.2+edgeSlope p q*(r.1-p.1)≤r.2

theorem sign {p q r : Point} {z : HPoint} (scale : z.At r) :
    let e := if p.1=q.1 then collinear else score
    (e.eval (coords (ordinary p) (ordinary q) z)<0 ↔ ¬ below p q r) := by
  by_cases same : p.1=q.1
  · rw [ite_eq_left same]
    change z.y-p.2*z.d<0 ↔ _
    rw [scale.2.2,sub_neg,mul_lt_mul_iff_left₀ scale.1]
    simp [below,edgeSlope,same]
  have nonzero := sub_ne_zero.mpr (Ne.symm same)
  have positive := mul_pos scale.1 (sq_pos_of_ne_zero nonzero)
  have eq : score.eval (coords (ordinary p) (ordinary q) z)=
      (r.2-(p.2+edgeSlope p q*(r.1-p.1)))*(z.d*(q.1-p.1)^2) := by
    change ((z.y-p.2*z.d)*(q.1-p.1)-(q.2-p.2)*(z.x-p.1*z.d))*(q.1-p.1)=_
    rw [scale.2.1,scale.2.2]
    unfold edgeSlope
    field_simp [nonzero]
    ring
  simp only [same,↓reduceIte,eq,below,not_le]
  rw [←zero_mul (z.d*(q.1-p.1)^2),mul_lt_mul_iff_left₀ positive,sub_neg]

theorem edge_flip (p q : Point) : edgeSlope p q=edgeSlope q p := by
  unfold edgeSlope
  rw [←neg_sub q.2 p.2,←neg_sub q.1 p.1,neg_div_neg_eq]

def scoring : Code := .branch (.equal 150 153) (evalCode collinear) (evalCode score)
def testRay : Code := .seq scoring
  (.branch (.less 163 19) (set 160 0) (set 160 1))

def bit (ok : Bool) : Word := .scalar (if ok then 1 else 0)

theorem test_exec (s : Mem) {p q r : Point} {z : HPoint} (scale : z.At r)
    (arg : Encoded s (coords (ordinary p) (ordinary q) z)) (zero : s.reg 19=.scalar 0) :
    ∃t,testRay.exec s=some t ∧ t.heap=s.heap ∧ t.reg 160=bit (decide (below p q r)) ∧
      ∀i : Reg,i.val<163 → i≠160 → t.reg i=s.reg i := by
  let e := if p.1=q.1 then collinear else score
  have fit : e.cells≤29 := by unfold e;split <;> decide
  obtain ⟨u,run,h,k,kept⟩ := eval_code s e fit _ arg
  have x : s.reg 150=.scalar p.1 := arg 0
  have y : s.reg 153=.scalar q.1 := arg 3
  have one : scoring.exec s=some u := by
    have cmp : (Comparison.equal 150 153).target s=some (decide (p.1=q.1)) := by simp [Comparison.target,x,y]
    rw [scoring,Script.exec,cmp,Option.bind_some]
    by_cases eq : p.1=q.1
    · rw [decide_eq_true eq,ite_eq_left rfl]
      simpa only [e,eq,↓reduceIte] using run
    rw [decide_eq_false eq,ite_eq_right (by decide : ¬ false=true)]
    simpa only [e,eq,↓reduceIte] using run
  have test : (Comparison.less 163 19).target u=some (decide (¬below p q r)) := by
    have cond : e.eval (coords (ordinary p) (ordinary q) z)<0 ↔ ¬below p q r := sign scale
    simp only [Comparison.target,k,(kept 19 (by decide)).trans zero,cond]
    rfl
  let t := u.put 160 (bit (decide (below p q r)))
  refine ⟨t,?_,h,rfl,fun i low ne => (Function.update_of_ne ne ..).trans (kept _ low)⟩
  simp only [testRay,Script.exec,one,Option.bind_some,test]
  by_cases yes : below p q r <;> simp [yes,t,bit,BridgeCode.set,assign,Script.exec,Atom.exec,Assignment.eval]

end Shadow

end DCH.Merger.Physical.PaperReplace.ClippedLookup.Bands
