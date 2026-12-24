module

public import DCH.Merger.Machine.ClippedMarkPacket
public import DCH.Merger.Machine.SharedPartnerWrite
public import DCH.Merger.Machine.BridgeRayCoordinates
import Mathlib.Tactic

/-! Construct shortcut coefficients from linked source payloads and publish
projected source samples in homogeneous clipped-vertex rows. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace.ClippedLookup
open PointerMachine FingerTree.Code BridgeCode SourceSplice Overlay SharedHandle SharedHandle.ContactPartners
open scoped Classical

def store3 (f g j : Fin 9) (x y z : Reg) : Code :=
  .seq (putField 183 f x) (.seq (putField 183 g y) (putField 183 j z))

theorem store_three (s : Mem) (i : ℕ) (base : s.reg 183=.ptr i) (live : i∈s.heap.keys)
    (f g j : Fin 9) (fg : f≠g) (fj : f≠j) (gj : g≠j) (x y z : Reg) :
    ∃t,(store3 f g j x y z).exec s=some t ∧ t.reg=s.reg ∧ t.heap.keys=s.heap.keys ∧
      read t.heap i f=some (s.reg x) ∧ read t.heap i g=some (s.reg y) ∧ read t.heap i j=some (s.reg z) ∧
      ∀a v,a≠i ∨ v≠f ∧ v≠g ∧ v≠j → read t.heap a v=read s.heap a v := by
  let b : Mem := {s with heap:=setField s.heap i f (s.reg x)}
  let c : Mem := {b with heap:=setField b.heap i g (s.reg y)}
  let t : Mem := {c with heap:=setField c.heap i j (s.reg z)}
  have lb : i∈b.heap.keys := by simpa only [b,set_keys] using live
  have lc : i∈c.heap.keys := by simpa only [c,set_keys] using lb
  have w₁ : (putField 183 f x : Code).exec s=some b := putField_exec base live
  have w₂ : (putField 183 g y : Code).exec b=some c := putField_exec (s:=b) base lb
  have w₃ : (putField 183 j z : Code).exec c=some t := putField_exec (s:=c) base lc
  refine ⟨t,by simp only [store3,Script.exec,w₁,Option.bind_some,w₂,w₃],rfl,by simp only [t,c,b,set_keys],?_,?_,?_,?_⟩
  · exact (read_set_other _ _ _ _ _ _ (.inr fj)).trans ((read_set_other _ _ _ _ _ _ (.inr fg)).trans (by simp [b,set_read live]))
  · exact (read_set_other _ _ _ _ _ _ (.inr gj)).trans (by simp [c,set_read lb])
  · simp [t,set_read lc]
  · intro a v ok
    exact (read_set_other _ _ _ _ _ _ (ok.imp_right fun h => h.2.2)).trans ((read_set_other _ _ _ _ _ _ (ok.imp_right fun h => h.2.1)).trans
      (read_set_other _ _ _ _ _ _ (ok.imp_right And.left)))

def sourceEquation : Code :=
  .seq (getX 181 184) <| .seq (getY 181 185) <| .seq (getX 182 186) <| .seq (getY 182 187) <|
    .seq (assign (.arithmetic .sub 187 185 188)) <| .seq (assign (.arithmetic .sub 186 184 189)) <|
    .seq (assign (.arithmetic .mul 185 189 190)) <| .seq (assign (.arithmetic .mul 188 184 191)) <|
    .seq (assign (.arithmetic .sub 190 191 190)) (store3 0 4 5 188 190 189)

/-- Initialize the three reusable coefficients of the cut through these two
physical source records using subtraction and multiplication. -/
theorem source_equation (s : Mem) (l r : Cell) (ordered : l.point.1<r.point.1)
    (addr : Shortcut→ℕ) (left : s.reg 181=.ptr l.addr) (right : s.reg 182=.ptr r.addr)
    (ldata : HasPayload s.heap l) (rdata : HasPayload s.heap r)
    (dst : s.reg 183=.ptr (addr ⟨l.point,r.point,ordered⟩)) (live : addr ⟨l.point,r.point,ordered⟩∈s.heap.keys) :
    let k : Shortcut := ⟨l.point,r.point,ordered⟩
    ∃t,(sourceEquation.code 5).Runs s t sourceEquation.cost s.size ∧ Equation t.heap addr k ∧
      t.heap.keys=s.heap.keys ∧ (∀i f,i≠addr k ∨ f≠0 ∧ f≠4 ∧ f≠5 → read t.heap i f=read s.heap i f) ∧
      ∀q : Reg,q.val<184 → t.reg q=s.reg q := by
  let k : Shortcut := ⟨l.point,r.point,ordered⟩
  let a := (s.put 184 (.ptr l.base)).put 184 (.scalar l.point.1)
  let b := (a.put 185 (.ptr l.base)).put 185 (.scalar l.point.2)
  let c := (b.put 186 (.ptr r.base)).put 186 (.scalar r.point.1)
  let d := (c.put 187 (.ptr r.base)).put 187 (.scalar r.point.2)
  let e := d.put 188 (.scalar (slope k))
  let f := e.put 189 (.scalar (denominator k))
  let g := f.put 190 (.scalar (l.point.2*denominator k))
  let h := g.put 191 (.scalar (slope k*l.point.1))
  let w := h.put 190 (.scalar (intercept k))
  have a₁ : (getX 181 184).exec s=some a := getX_exec ldata left
  have a₂ : (getY 181 185).exec a=some b := getY_exec ldata left
  have a₃ : (getX 182 186).exec b=some c := getX_exec rdata right
  have a₄ : (getY 182 187).exec c=some d := getY_exec rdata right
  have a₅ : (assign (.arithmetic .sub 187 185 188) : Code).exec d=some e := rfl
  have a₆ : (assign (.arithmetic .sub 186 184 189) : Code).exec e=some f := rfl
  have a₇ : (assign (.arithmetic .mul 185 189 190) : Code).exec f=some g := rfl
  have a₈ : (assign (.arithmetic .mul 188 184 191) : Code).exec g=some h := rfl
  have a₉ : (assign (.arithmetic .sub 190 191 190) : Code).exec h=some w := rfl
  obtain ⟨t,write,regs,keys,n,m,p,keep⟩ := store_three w (addr k) dst live 0 4 5 (by decide) (by decide) (by decide) 188 190 189
  have ex : sourceEquation.exec s=some t := by simp only [sourceEquation,Script.exec,a₁,Option.bind_some,a₂,a₃,a₄,a₅,a₆,a₇,a₈,a₉,write]
  refine ⟨t,(sourceEquation.sound 5 ex).1,⟨n,m,p⟩,keys,keep,?_⟩
  intro q low
  have ne (z : Reg) (big : 184≤z.val) : q≠z := fun eq => (low.trans_le big).ne (congrArg Fin.val eq)
  simp only [regs,w,h,g,f,e,d,c,b,a,Store.put,Function.update_of_ne (ne 184 (by decide)),Function.update_of_ne (ne 185 (by decide)),
    Function.update_of_ne (ne 186 (by decide)),Function.update_of_ne (ne 187 (by decide)),Function.update_of_ne (ne 188 (by decide)),
    Function.update_of_ne (ne 189 (by decide)),Function.update_of_ne (ne 190 (by decide)),Function.update_of_ne (ne 191 (by decide))]

/-- An uncut input uses scale one. A cut projection uses the horizontal
width of its two defining source vertices, which is strictly positive. -/
def projected (m : MarkedVertex) : RayScan.Homogeneous :=
  match m.owner with
  | none => ⟨m.p.1,m.p.2,1⟩
  | some k => ⟨m.p.1*denominator k,slope k*m.p.1+intercept k,denominator k⟩

theorem projected_at (m : MarkedVertex) : (projected m).At m.project := by
  cases m with
  | mk p opt => cases opt with
    | none => simp [projected,RayScan.Homogeneous.At,MarkedVertex.project]
    | some k => exact ⟨denominator_pos k,rfl,(height_product k p.1).symm⟩

def projectionValues : Code :=
  .branch (.equal 168 5)
    (.seq (assign (.copy 164 184)) <| .seq (assign (.copy 165 185)) (set 186 1))
    (.seq (load 168 0 185) <| .seq (load 168 4 187) <| .seq (load 168 5 186) <|
      .seq (assign (.arithmetic .mul 164 186 184)) <| .seq (assign (.arithmetic .mul 185 164 185))
        (assign (.arithmetic .add 185 187 185)))

def placeProjection : Code := .seq projectionValues (store3 3 4 5 184 185 186)

def Sample (h : Storage) (i : ℕ) (p : Point) : Prop :=
  ∃v : RayScan.Homogeneous,v.At p ∧ read h i 3=some (.scalar v.x) ∧ read h i 4=some (.scalar v.y) ∧ read h i 5=some (.scalar v.d)

theorem Sample.column {h i p} (sample : Sample h i p) : Column h i p := by
  obtain ⟨v,ok,num,_,den⟩ := sample
  exact ⟨v.d,ok.1,ok.2.1 ▸ num,den⟩

theorem projection_values (s : Mem) (m : MarkedVertex) (addr : Shortcut→ℕ)
    (x : s.reg 164=.scalar m.p.1) (y : s.reg 165=.scalar m.p.2)
    (null : s.reg 5=.nil) (owner : s.reg 168=name (m.owner.map addr)) (eqs : ∀k∈m.owner,Equation s.heap addr k) :
    let v := projected m
    ∃w,projectionValues.exec s=some w ∧ w.heap=s.heap ∧ w.reg 184=.scalar v.x ∧ w.reg 185=.scalar v.y ∧ w.reg 186=.scalar v.d ∧
      ∀q : Reg,q∉([184,185,186,187] : List Reg) → w.reg q=s.reg q := by
  cases own : m.owner with
  | none =>
    let a := s.put 184 (.scalar m.p.1)
    let b := a.put 185 (.scalar m.p.2)
    let w := b.put 186 (.scalar 1)
    have emp : s.reg 168=.nil := by simpa [own,name] using owner
    have a₁ : (assign (.copy 164 184) : Code).exec s=some a := by simp [assign,Script.exec,Atom.exec,Assignment.eval,a,x]
    have a₂ : (assign (.copy 165 185) : Code).exec a=some b := by simp [assign,Script.exec,Atom.exec,Assignment.eval,a,b,Store.put,Function.update,y]
    have a₃ : (set 186 1).exec b=some w := by simp [BridgeCode.set,assign,Script.exec,Atom.exec,Assignment.eval,w]
    refine ⟨w,by simp [projectionValues,Script.exec,Comparison.target,emp,null,a₁,a₂,a₃],rfl,?_,?_,?_,?_⟩
    · simp [w,b,a,Store.put,Function.update,projected,own]
    · simp [w,b,Store.put,Function.update,projected,own]
    · simp [w,Store.put,projected,own]
    · intro q nf;simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at nf
      simp [w,b,a,Store.put,nf]
  | some k =>
    obtain ⟨dy,co,den⟩ := eqs k own
    have at_ : s.reg 168=.ptr (addr k) := by simpa [own,name] using owner
    let a := s.put 185 (.scalar (slope k))
    let b := a.put 187 (.scalar (intercept k))
    let c := b.put 186 (.scalar (denominator k))
    let e := c.put 184 (.scalar (m.p.1*denominator k))
    let f := e.put 185 (.scalar (slope k*m.p.1))
    let w := f.put 185 (.scalar (slope k*m.p.1+intercept k))
    have a₁ : (load 168 0 185 : Code).exec s=some a := read_exec at_ dy
    have a₂ : (load 168 4 187 : Code).exec a=some b := read_exec (show a.reg 168=.ptr (addr k) from at_) co
    have a₃ : (load 168 5 186 : Code).exec b=some c := read_exec (show b.reg 168=.ptr (addr k) from at_) den
    have a₄ : (assign (.arithmetic .mul 164 186 184) : Code).exec c=some e := by
      simp [e,c,b,a,assign,Script.exec,Atom.exec,Assignment.eval,Store.put,Function.update,Arithmetic.eval,x]
    have a₅ : (assign (.arithmetic .mul 185 164 185) : Code).exec e=some f := by
      simp [f,e,c,b,a,assign,Script.exec,Atom.exec,Assignment.eval,Store.put,Function.update,Arithmetic.eval,x]
    have a₆ : (assign (.arithmetic .add 185 187 185) : Code).exec f=some w := rfl
    refine ⟨w,by simp [projectionValues,Script.exec,Comparison.target,at_,null,a₁,a₂,a₃,a₄,a₅,a₆],rfl,?_,?_,?_,?_⟩
    · simp [w,f,e,Store.put,Function.update,projected,own]
    · simp [w,Store.put,projected,own]
    · simp [w,f,e,c,Store.put,Function.update,projected,own]
    · intro q nf;simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at nf
      simp [w,f,e,c,b,a,Store.put,nf]

/-- The final three writes use the archived owner coefficients and the raw
input coordinates. A clipped thread consumes the resulting point directly. -/
theorem place_projection (s : Mem) (m : MarkedVertex) (addr : Shortcut→ℕ) (i : ℕ)
    (x : s.reg 164=.scalar m.p.1) (y : s.reg 165=.scalar m.p.2)
    (null : s.reg 5=.nil) (owner : s.reg 168=name (m.owner.map addr)) (eqs : ∀k∈m.owner,Equation s.heap addr k)
    (dst : s.reg 183=.ptr i) (live : i∈s.heap.keys) :
    ∃t,(placeProjection.code 5).Runs s t placeProjection.cost s.size ∧ Sample t.heap i m.project ∧
      t.heap.keys=s.heap.keys ∧ (∀j f,j≠i ∨ f≠3 ∧ f≠4 ∧ f≠5 → read t.heap j f=read s.heap j f) ∧
      ∀q : Reg,q∉([184,185,186,187] : List Reg) → t.reg q=s.reg q := by
  obtain ⟨w,load_,heap,xv,yv,dv,regs⟩ := projection_values s m addr x y null owner eqs
  obtain ⟨t,put_,ports,keys,n,p,d,keep⟩ := store_three w i ((regs 183 (by decide)).trans dst) (heap ▸ live)
    3 4 5 (by decide) (by decide) (by decide) 184 185 186
  have run : placeProjection.exec s=some t := by simp only [placeProjection,Script.exec,load_,Option.bind_some,put_]
  exact ⟨t,(placeProjection.sound 5 run).1,⟨_,projected_at m,xv ▸ n,yv ▸ p,dv ▸ d⟩,keys.trans (congrArg Finmap.keys heap),
    fun _ _ h => (keep _ _ h).trans (congrArg (fun h => read h _ _) heap),fun q h => ports ▸ regs q h⟩

end DCH.Merger.Physical.PaperReplace.ClippedLookup
