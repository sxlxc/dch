module

public import DCH.Merger.Machine.ScanPivotNativeHostMirrorCoreShadowPrepare
import Mathlib.Tactic

/-! A missing ray contributes no color. A present ray uses the column shortcut before the supporting neighbor is read. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace.ClippedLookup.Bands
open PointerMachine FingerTree.Code BridgeCode SourceSplice Overlay ApplyShortcuts SpliceView SharedHandle SharedHandle.Alignment SharedHandle.Creation
open scoped Classical

namespace Shadow
open HullScan EqualityIndex Direct.Junction

def exitSample (h : Storage) (port : Word) : Option Point → Prop
  | none => port=.nil
  | some r => ∃j,port=.ptr j ∧ Sample h j r

def colorBit (right : Bool) (p : Point) (q z : Option Point) : Bool :=
  z.any fun r => active right p r || under p r q

def ray (right : Bool) : Code :=
  .branch (.equal (contact right) 5) (set 160 0) <| .seq (prepare right) <|
    .branch (ahead right) (incident right) (set 160 1)

theorem ray_exec (s : Mem) (right : Bool) {p q i z}
    (ptr : s.reg 147=.ptr i) (pay : payloadAt s.heap i=some p) (adj : edge s.heap i right q)
    (exit_ : exitSample s.heap (s.reg (contact right)) z) (nil_ : s.reg 5=.nil) (zero : s.reg 19=.scalar 0) :
    ∃t,(ray right).exec s=some t ∧ t.heap=s.heap ∧ t.reg 160=bit (colorBit right p q z) ∧
      ∀k : Reg,k.val<150 → t.reg k=s.reg k := by
  cases z with
  | none =>
    have test : (Comparison.equal (contact right) 5).target s=some true := by
      simp [Comparison.target,nil_]
      exact exit_
    refine ⟨s.put 160 (.scalar 0),?_,rfl,rfl,fun i low => Function.update_of_ne
      (by intro eq;subst i;contradiction : i≠160) ..⟩
    simp only [ray,Script.exec,test,Option.bind_some,↓reduceIte]
    rfl
  | some z =>
    obtain ⟨j,at_,sample⟩ := exit_
    have test : (Comparison.equal (contact right) 5).target s=some false := by simp [Comparison.target,at_,nil_]
    obtain ⟨u,d,one,h,data,ok,scan,held⟩ := prepare_exec s right ptr at_ pay sample
    cases eq : active right p z with
    | true =>
      refine ⟨u.put 160 (.scalar 1),?_,h,?_,fun i low => (Function.update_of_ne
        (by intro eq';subst i;contradiction : i≠160) ..).trans (held _ low)⟩
      · simp only [ray,Script.exec,test,Option.bind_some,Bool.false_eq_true,↓reduceIte,one,scan,eq,Bool.not_true]
        rfl
      simp [Store.put,colorBit,eq,bit]
    | false =>
      obtain ⟨t,two,k,value,kept⟩ := incident_exec u right (h ▸ adj) ((held _ (by decide)).trans ptr)
        data ok ((held _ (by decide)).trans nil_) ((held _ (by decide)).trans zero)
      refine ⟨t,?_,k.trans h,?_,fun i low => (kept _ low).trans (held _ low)⟩
      · simp only [ray,Script.exec,test,Option.bind_some,Bool.false_eq_true,↓reduceIte,one,scan,eq,Bool.not_false,two]
      simpa [colorBit,eq] using value

end Shadow

end DCH.Merger.Physical.PaperReplace.ClippedLookup.Bands
