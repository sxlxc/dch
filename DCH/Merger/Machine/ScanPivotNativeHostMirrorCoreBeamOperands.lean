module

public import DCH.Merger.Machine.ScanPivotNativeHostMirrorCoreBeamCollect
import Mathlib.Tactic

/-! Load the homogeneous edge endpoints next to their computed signed residuals. Both transmitted weights come from reads of those very same records. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace.ClippedLookup.Bands
open PointerMachine FingerTree.Code BridgeCode SourceSplice Overlay ApplyShortcuts SpliceView SharedHandle SharedHandle.Alignment SharedHandle.Creation
open scoped Classical

namespace Beam
open HullScan Set

variable {r : Probe} {e : Edge} {p q z : Point} {a b : HPoint} {u v x y c : ℝ}
variable {s t w : Mem}
open Shadow EqualityIndex
variable {adj : Option Point} {right : Bool}

def moveWeights : Code :=
  .seq (assign (.copy 159 156)) <| .seq (assign (.copy 160 157)) (assign (.copy 155 158))

def arrange : Code := .seq (triple 145 150 151 152) <| .seq (triple 146 153 154 155) moveWeights

theorem arrange_exec {i j} (args : Supplied s r) (lo : s.reg 145=.ptr i) (hi : s.reg 146=.ptr j)
    (left : Triple s.heap i a) (high : Triple s.heap j b)
    (sx : s.reg 159=.scalar x) (sy : s.reg 160=.scalar y) :
    ∃t,arrange.exec s=some t ∧ t.heap=s.heap ∧ Ready t r a b x y ∧
      ∀j : Reg,j.val<150 → t.reg j=s.reg j := by
  obtain ⟨u,run,h,ax,ay,ad,k⟩ := left.exec 145 150 151 152 lo
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have right : Triple u.heap j b := h ▸ high
  obtain ⟨v,next,g,bx,by_,bd,m⟩ := right.exec 146 153 154 155
    ((k _ (by decide) (by decide) (by decide)).trans hi)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  let t := ((v.put 156 (.scalar x)).put 157 (.scalar y)).put 158 (.scalar b.d)
  have keep (l : Reg) (a0 : l≠150) (a1 : l≠151) (a2 : l≠152)
      (b0 : l≠153) (b1 : l≠154) (b2 : l≠155) : v.reg l=s.reg l :=
    (m _ b0 b1 b2).trans (k _ a0 a1 a2)
  have vx := (keep 159 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans sx
  have vy := (keep 160 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans sy
  have move_ : moveWeights.exec v=some t := by
    simp [moveWeights,assign,Script.exec,Atom.exec,Assignment.eval,vx,vy,bd,t,Store.put,Function.update]
  have stable (l : Reg) (low : l.val<150) : t.reg l=s.reg l := by
    have ne (j : Reg) (upper : 150≤j.val) : l≠j := fun eq => (low.trans_le upper).ne (congrArg Fin.val eq)
    simp only [t,Store.put,Function.update_of_ne (ne 158 (by decide)),Function.update_of_ne (ne 157 (by decide)),
      Function.update_of_ne (ne 156 (by decide))]
    exact keep _ (ne _ (by decide)) (ne _ (by decide)) (ne _ (by decide))
      (ne _ (by decide)) (ne _ (by decide)) (ne _ (by decide))
  refine ⟨t,by simp only [arrange,Script.exec,run,next,move_,Option.bind_some],g.trans h,
    ⟨⟨(stable _ (by decide)).trans args.nil_,(stable _ (by decide)).trans args.zero,
      by rw [stable _ (by decide),args.mode],?_⟩,?_⟩,stable⟩
  · exact (keep 162 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans args.base
  intro l
  fin_cases l
  · exact (m 150 (by decide) (by decide) (by decide)).trans ax
  · exact (m 151 (by decide) (by decide) (by decide)).trans ay
  · exact (m 152 (by decide) (by decide) (by decide)).trans ad
  · exact bx
  · exact by_
  · exact bd
  · rfl
  · rfl
  rfl

def collect : Code := .seq (draw 145 159) <| .seq (draw 146 160) arrange

theorem collect_exec {i j} (args : Source s p adj right)
    (lo : s.reg 145=.ptr i) (hi : s.reg 146=.ptr j)
    (left : Triple s.heap i a) (high : Triple s.heap j b) :
    ∃t,collect.exec s=some t ∧ t.heap=s.heap ∧
      Ready t (rayOf p adj right) a b (measured p adj a) (measured p adj b) ∧
      ∀j : Reg,j.val<150 → t.reg j=s.reg j := by
  obtain ⟨u,run,h,src,x,k,_⟩ := draw_exec 145 159 (by decide) (by decide) (by decide) lo left args
  obtain ⟨v,two,g,next,y,m,l⟩ := draw_exec 146 160 (by decide) (by decide) (by decide)
    ((k _ (by decide)).trans hi) (h ▸ high) src
  have base := g.trans h
  have stable (j : Reg) (low : j.val<156) := (m j low).trans (k j low)
  obtain ⟨t,three,ht,ready,rest⟩ := arrange_exec next.toSupplied ((stable _ (by decide)).trans lo)
    ((stable _ (by decide)).trans hi) (base ▸ left) (base ▸ high) ((l (by decide)).trans x) y
  exact ⟨t,by simp only [collect,Script.exec,run,two,three,Option.bind_some],ht.trans base,ready,
    fun j low => (rest j low).trans (stable _ (by omega))⟩

end Beam

end DCH.Merger.Physical.PaperReplace.ClippedLookup.Bands
