module

public import DCH.Merger.Machine.ScanPivotNativeHostMirrorCoreWindowPolynomial
import Mathlib.Tactic

/-! Execute a projection using the two neighboring sample pointers and the actual guard record. The projection is the one in the phase array. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace.ClippedLookup.Bands
open PointerMachine FingerTree.Code BridgeCode SourceSplice Overlay ApplyShortcuts SpliceView SharedHandle SharedHandle.Alignment SharedHandle.Creation
open scoped Classical

open HullScan

def readOperands (a b z : Reg) : Code :=
  .seq (triple a 150 151 152) <| .seq (triple b 153 154 155) <|
  .seq (load z 3 156) <| .seq (set 157 0) (load z 5 158)

theorem read_operands (s : Mem) (a b z : Reg) {i j n p q x}
    (pa : s.reg a=.ptr i) (pb : s.reg b=.ptr j) (pz : s.reg z=.ptr n)
    (sa : Sample s.heap i p) (sb : Sample s.heap j q) (col : Column s.heap n x)
    (loA : a.val<150) (loB : b.val<150) (loZ : z.val<150) :
    ∃(t : Mem) (u v : HPoint) (d : ℝ),(readOperands a b z).exec s=some t ∧ t.heap=s.heap ∧
      u.At p ∧ v.At q ∧ 0<d ∧ Encoded t (datum u v x.1 d) ∧ ∀k : Reg,k.val<150 → t.reg k=s.reg k := by
  have diff (i : Reg) (low : i.val<150) (j : Reg) (high : 150≤j.val) : i≠j :=
    fun e => (low.trans_le high).ne (congrArg Fin.val e)
  obtain ⟨s₁,u,one,h₁,up,ux,uy,ud,keep₁⟩ := triple_exec s sa a 150 151 152 pa
    (diff _ loA _ (by decide)) (diff _ loA _ (by decide)) (by decide) (by decide) (by decide)
  have low₁ (k : Reg) (h : k.val<150) : s₁.reg k=s.reg k :=
    keep₁ k (diff _ h _ (by decide)) (diff _ h _ (by decide)) (diff _ h _ (by decide))
  obtain ⟨s₂,v,two,h₂,vq,vx,vy,vd,keep₂⟩ := triple_exec s₁ (h₁ ▸ sb) b 153 154 155
    ((low₁ b loB).trans pb) (diff _ loB _ (by decide)) (diff _ loB _ (by decide))
    (by decide) (by decide) (by decide)
  have low₂ (k : Reg) (h : k.val<150) : s₂.reg k=s.reg k :=
    (keep₂ k (diff _ h _ (by decide)) (diff _ h _ (by decide)) (diff _ h _ (by decide))).trans (low₁ k h)
  obtain ⟨d,pos,nx,dn⟩ := col
  let s₃ := s₂.put 156 (.scalar (x.1*d))
  let s₄ := s₃.put 157 (.scalar 0)
  let t := s₄.put 158 (.scalar d)
  have three : (load z 3 156 : Code).exec s₂=some s₃ :=
    read_exec ((low₂ _ loZ).trans pz) (h₂ ▸ h₁ ▸ nx)
  have four : (set 157 0 : Code).exec s₃=some s₄ := rfl
  have zr : s₄.reg z=.ptr n :=
    (Function.update_of_ne (diff z loZ 157 (by decide)) ..).trans
      ((Function.update_of_ne (diff z loZ 156 (by decide)) ..).trans ((low₂ z loZ).trans pz))
  have five : (load z 5 158 : Code).exec s₄=some t := read_exec zr (h₂ ▸ h₁ ▸ dn)
  have stays (k : Reg) (lt : k.val<156) : t.reg k=s₂.reg k := by
    have ne (j : Reg) (h : 156≤j.val) : k≠j := fun e => (lt.trans_le h).ne (congrArg Fin.val e)
    simp [t,s₄,s₃,Store.put,ne 156 (by decide),ne 157 (by decide),ne 158 (by decide)]
  refine ⟨t,u,v,d,?_,h₂.trans h₁,up,vq,pos,?_,fun k lt => (stays _ (by omega)).trans (low₂ k lt)⟩
  · simp only [readOperands,Script.exec,one,two,three,four,five,Option.bind_some]
  intro k
  fin_cases k <;> first
    | rfl
    | exact (stays _ (by decide)).trans vx
    | exact (stays _ (by decide)).trans vy
    | exact (stays _ (by decide)).trans vd
    | exact (stays _ (by decide)).trans ((keep₂ _ (by decide) (by decide) (by decide)).trans ux)
    | exact (stays _ (by decide)).trans ((keep₂ _ (by decide) (by decide) (by decide)).trans uy)
    | exact (stays _ (by decide)).trans ((keep₂ _ (by decide) (by decide) (by decide)).trans ud)

def projectAt (a b z : Reg) : Code := .seq (readOperands a b z) interpolate

theorem project_at (s : Mem) (a b z : Reg) {i j n} {x value : Point}
    (pa : s.reg a=.ptr i) (pb : s.reg b=.ptr j) (pz : s.reg z=.ptr n)
    (edge : Beside s.heap i j x.1 value) (col : Column s.heap n x)
    (loA : a.val<150) (loB : b.val<150) (loZ : z.val<150) :
    ∃t,(projectAt a b z).exec s=some t ∧ t.heap=s.heap ∧ Nonempty (Output t value 159 160 161) ∧
      ∀k : Reg,k.val<150 → t.reg k=s.reg k := by
  obtain ⟨m,u,v,d,first,h,pu,pv,pos,encoded,kept⟩ := read_operands s a b z pa pb pz edge.left edge.right col loA loB loZ
  obtain ⟨t,last,heap,entry,keep⟩ := interpolate_exec m u v pu pv (edge.interval.1.trans_lt edge.interval.2) pos encoded
  refine ⟨t,?_,heap.trans h,edge.height ▸ entry,fun k lt => (keep k (by omega)).trans (kept k lt)⟩
  simp only [projectAt,Script.exec,first,last,Option.bind_some]

end DCH.Merger.Physical.PaperReplace.ClippedLookup.Bands
