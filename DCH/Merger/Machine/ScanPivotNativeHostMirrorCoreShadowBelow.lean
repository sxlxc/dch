module

public import DCH.Merger.Machine.ScanPivotNativeHostMirrorCoreShadowRead
import Mathlib.Tactic

/-! Read the neighbor field only along the indicated side and test the halfplane using homogeneous ray coordinates. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace.ClippedLookup.Bands
open PointerMachine FingerTree.Code BridgeCode SourceSplice Overlay ApplyShortcuts SpliceView SharedHandle SharedHandle.Alignment SharedHandle.Creation
open scoped Classical

namespace Shadow
open HullScan EqualityIndex Direct.Junction

def compareAt : Code := .seq (values 159 153 154 155) testRay

def field (right : Bool) : Fin 9 := if right then 8 else 1

def incident (right : Bool) : Code :=
  .seq (load 147 (field right) 159) <| .branch (.equal 159 5) (set 160 0) compareAt

def edge (h : Storage) (i : ℕ) (right : Bool) (q : Option Point) : Prop :=
  match q with
  | none => FingerTree.Code.read h i (field right)=some Word.nil
  | some p => ∃j,FingerTree.Code.read h i (field right)=some (Word.ptr j) ∧ payloadAt h j=some p

def Args (s : Mem) (p : Point) (z : HPoint) :=
  s.reg 150=.scalar p.1 ∧ s.reg 151=.scalar p.2 ∧ s.reg 152=.scalar 1 ∧
  s.reg 156=.scalar z.x ∧ s.reg 157=.scalar z.y ∧ s.reg 158=.scalar z.d

theorem compare_at (s : Mem) {p q r z j} (found : payloadAt s.heap j=some q)
    (ptr : s.reg 159=.ptr j) (arg : Args s p z) (at_ : z.At r) (zero : s.reg 19=.scalar 0) :
    ∃t,compareAt.exec s=some t ∧ t.heap=s.heap ∧ t.reg 160=bit (decide (below p q r)) ∧
      ∀i : Reg,i.val<150 → t.reg i=s.reg i := by
  obtain ⟨u,one,h,x,y,d,keep⟩ := values_exec (x:=153) (y:=154) (d:=155) s found ptr
    (by decide) (by decide) (by decide) (by decide)
  obtain ⟨px,py,pd,zx,zy,zd⟩ := arg
  have data : Encoded u (coords (ordinary p) (ordinary q) z) := by
    intro i
    fin_cases i
    · exact (keep _ (by decide) (by decide) (by decide)).trans px
    · exact (keep _ (by decide) (by decide) (by decide)).trans py
    · exact (keep _ (by decide) (by decide) (by decide)).trans pd
    · exact x
    · exact y
    · exact d
    · exact (keep _ (by decide) (by decide) (by decide)).trans zx
    · exact (keep _ (by decide) (by decide) (by decide)).trans zy
    · exact (keep _ (by decide) (by decide) (by decide)).trans zd
  obtain ⟨t,two,g,k,held⟩ := test_exec u at_ data ((keep _ (by decide) (by decide) (by decide)).trans zero)
  refine ⟨t,by simp only [compareAt,Script.exec,one,two,Option.bind_some],g.trans h,k,?_⟩
  intro i low
  have diff (j : Reg) (hi : 150≤j.val) : i≠j := fun e => (low.trans_le hi).ne (congrArg Fin.val e)
  exact (held i (by omega) (diff _ (by decide))).trans (keep _ (diff _ (by decide)) (diff _ (by decide)) (diff _ (by decide)))

def under (p r : Point) (q : Option Point) := q.any fun x => decide (below p x r)

theorem incident_exec (s : Mem) (right : Bool) {p q r z i}
    (adj : edge s.heap i right q) (ptr : s.reg 147=.ptr i) (arg : Args s p z)
    (at_ : z.At r) (nil_ : s.reg 5=.nil) (zero : s.reg 19=.scalar 0) :
    ∃t,(incident right).exec s=some t ∧ t.heap=s.heap ∧ t.reg 160=bit (under p r q) ∧
      ∀i : Reg,i.val<150 → t.reg i=s.reg i := by
  cases q with
  | none =>
    let u := s.put 159 .nil
    have one : (load 147 (field right) 159 : Code).exec s=some u := read_exec ptr adj
    have niltest : (Comparison.equal 159 5).target u=some true := by simp [Comparison.target,u,Store.put,Function.update,nil_]
    refine ⟨u.put 160 (.scalar 0),?_,rfl,rfl,?_⟩
    · simp only [incident,Script.exec,one,Option.bind_some,niltest,↓reduceIte]
      rfl
    intro j low
    have diff (l : Reg) (hi : 150≤l.val) : j≠l := fun e => (low.trans_le hi).ne (congrArg Fin.val e)
    simp [u,Store.put,diff 159 (by decide),diff 160 (by decide)]
  | some q =>
    obtain ⟨j,next,pay⟩ := adj
    let u := s.put 159 (.ptr j)
    have one : (load 147 (field right) 159 : Code).exec s=some u := read_exec ptr next
    have niltest : (Comparison.equal 159 5).target u=some false := by simp [Comparison.target,u,Store.put,Function.update,nil_]
    have data : Args u p z := arg
    obtain ⟨t,two,h,k,held⟩ := compare_at u pay rfl data at_ zero
    refine ⟨t,?_,h,k,?_⟩
    · simp only [incident,Script.exec,one,Option.bind_some,niltest,Bool.false_eq_true,↓reduceIte,two]
    intro l low
    exact (held l low).trans (Function.update_of_ne (by intro eq;subst l;contradiction : l≠159) ..)

end Shadow

end DCH.Merger.Physical.PaperReplace.ClippedLookup.Bands
