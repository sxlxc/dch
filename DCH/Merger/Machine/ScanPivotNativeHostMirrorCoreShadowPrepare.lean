module

public import DCH.Merger.Machine.ScanPivotNativeHostMirrorCoreShadowBelow
import Mathlib.Tactic

/-! Compare the projected ray exit column and load operands without exposing a rank as an address. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace.ClippedLookup.Bands
open PointerMachine FingerTree.Code BridgeCode SourceSplice Overlay ApplyShortcuts SpliceView SharedHandle SharedHandle.Alignment SharedHandle.Creation
open scoped Classical

namespace Shadow
open HullScan EqualityIndex Direct.Junction

def contact (right : Bool) : Reg := if right then 149 else 148
def active (right : Bool) (p r : Point) := if right then decide (r.1≤p.1) else decide (p.1≤r.1)
def ahead (right : Bool) : Comparison R := if right then .less 159 156 else .less 156 159

def prepare (right : Bool) : Code := .seq (values 147 150 151 152) <| .seq (triple (contact right) 156 157 158) <|
  assign (.arithmetic .mul 150 158 159)

theorem prepare_exec (s : Mem) (right : Bool) {i j p r}
    (ptr : s.reg 147=.ptr i) (at_ : s.reg (contact right)=.ptr j) (pay : payloadAt s.heap i=some p)
    (sample : Sample s.heap j r) :
    ∃t z,(prepare right).exec s=some t ∧ t.heap=s.heap ∧ Args t p z ∧ z.At r ∧
      (ahead right).target t=some (!(active right p r)) ∧
      ∀k : Reg,k.val<150 → t.reg k=s.reg k := by
  obtain ⟨u,one,h,x,y,d,keep⟩ := values_exec (x:=150) (y:=151) (d:=152) s pay ptr
    (by decide) (by decide) (by decide) (by decide)
  have low (k : Reg) (m : k.val<150) : u.reg k=s.reg k := by
    have diff (j : Reg) (hi : 150≤j.val) : k≠j := fun e => (m.trans_le hi).ne (congrArg Fin.val e)
    exact keep k (diff _ (by decide)) (diff _ (by decide)) (diff _ (by decide))
  obtain ⟨v,z,two,hv,at_z,zx,zy,zd,held⟩ := triple_exec u (h ▸ sample) (contact right) 156 157 158
    ((low _ (by cases right <;> decide)).trans at_) (by cases right <;> decide) (by cases right <;> decide)
    (by decide) (by decide) (by decide)
  have ux := (held 150 (by decide) (by decide) (by decide)).trans x
  let t := v.put 159 (.scalar (p.1*z.d))
  have three : (assign (.arithmetic .mul 150 158 159) : Code).exec v=some t := by
    simp [t,assign,Script.exec,Atom.exec,Assignment.eval,Arithmetic.eval,ux,zd]
  refine ⟨t,z,by simp only [prepare,Script.exec,one,two,three,Option.bind_some],hv.trans h,
    ⟨ux,(held _ (by decide) (by decide) (by decide)).trans y,(held _ (by decide) (by decide) (by decide)).trans d,zx,zy,zd⟩,at_z,?_,?_⟩
  · have tx : t.reg 156=.scalar (r.1*z.d) := (at_z.2.1 ▸ zx : v.reg 156=.scalar (r.1*z.d))
    have test : t.reg 159=.scalar (p.1*z.d) := rfl
    cases right <;> simp [ahead,active,Comparison.target,tx,test,mul_lt_mul_iff_left₀ at_z.1]
    · rcases lt_or_ge r.1 p.1 with lt|ge
      · simp [lt,lt.not_ge]
      simp [ge,ge.not_gt]
    rcases lt_or_ge p.1 r.1 with lt|ge
    · simp [lt,lt.not_ge]
    simp [ge,ge.not_gt]
  intro i bound
  have diff (j : Reg) (hi : 150≤j.val) : i≠j := fun e => (bound.trans_le hi).ne (congrArg Fin.val e)
  exact (Function.update_of_ne (diff 159 (by decide)) ..).trans ((held i (diff _ (by decide))
    (diff _ (by decide)) (diff _ (by decide))).trans (low _ bound))

end Shadow

end DCH.Merger.Physical.PaperReplace.ClippedLookup.Bands
