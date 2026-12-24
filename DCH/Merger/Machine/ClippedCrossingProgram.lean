module

public import DCH.Merger.Machine.ClippedCrossing
import Mathlib.Tactic

/-! Evaluate a candidate cut on a directed source edge. Both endpoint
shells and the owner row are followed on the physical heap. The result
includes an exact strict-intersection flag and three coordinate registers.
The public source guards and all loop registers below 170 are preserved. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace.ClippedLookup
open PointerMachine FingerTree.Code BridgeCode SourceSplice Overlay SharedHandle.ContactPartners CertificateDifference
open scoped Classical

def crossInputs : Code := .seq (getX 154 170) <| .seq (getY 154 171) <| .seq (getX 155 172) <| .seq (getY 155 173) <|
  .seq (load 168 0 174) <| .seq (load 168 4 175) (load 168 5 176)

/-- The split at each register range retains the operands required by the
next arithmetic block and keeps the public ports below 170 untouched. -/
private def Below (s t : Mem) (n : ℕ) := ∀j : Reg,j.val<n → t.reg j=s.reg j

private theorem binary_step (s : Mem) (op : Arithmetic) (a b dst : Reg) {x y : ℝ}
    (left : s.reg a=.scalar x) (right : s.reg b=.scalar y) :
    ∃t,(assign (.arithmetic op a b dst) : Code).exec s=some t ∧ t.heap=s.heap ∧
      t.reg dst=.scalar (op.eval x y) ∧ ∀j,j≠dst → t.reg j=s.reg j := by
  refine ⟨s.put dst (.scalar (op.eval x y)),?_,rfl,by simp [Store.put],fun _ ne => Function.update_of_ne ne ..⟩
  simp [assign,Script.exec,Atom.exec,Assignment.eval,left,right]

def edgeBasis : Code :=
  .seq (assign (.arithmetic .sub 172 170 177)) <|
  .seq (assign (.arithmetic .sub 173 171 178)) <|
  .seq (assign (.arithmetic .mul 171 177 179)) <|
  .seq (assign (.arithmetic .mul 170 178 180)) (assign (.arithmetic .sub 179 180 179))

private theorem edgeBasis_exec (s : Mem) {x₁ y₁ x₂ y₂ : ℝ}
    (at_x₁ : s.reg 170=.scalar x₁)
    (at_y₁ : s.reg 171=.scalar y₁)
    (at_x₂ : s.reg 172=.scalar x₂)
    (at_y₂ : s.reg 173=.scalar y₂)
    : ∃t,edgeBasis.exec s=some t ∧ t.heap=s.heap ∧ Below s t 177 ∧
      t.reg 177=.scalar (x₂-x₁) ∧ t.reg 178=.scalar (y₂-y₁) ∧ t.reg 179=.scalar (y₁*(x₂-x₁)-x₁*(y₂-y₁)) := by
  obtain ⟨s1,run_dx,heap_dx,val_dx,keep_dx⟩ := binary_step s .sub 172 170 177
    (at_x₂) (at_x₁)
  obtain ⟨s2,run_dy,heap_dy,val_dy,keep_dy⟩ := binary_step s1 .sub 173 171 178
    ((keep_dx 173 (by decide)).trans (at_y₂)) ((keep_dx 171 (by decide)).trans (at_y₁))
  obtain ⟨s3,run_interceptLeft,heap_interceptLeft,val_interceptLeft,keep_interceptLeft⟩ := binary_step s2 .mul 171 177 179
    ((keep_dy 171 (by decide)).trans ((keep_dx 171 (by decide)).trans (at_y₁))) ((keep_dy 177 (by decide)).trans (val_dx))
  obtain ⟨s4,run_interceptRight,heap_interceptRight,val_interceptRight,keep_interceptRight⟩ := binary_step s3 .mul 170 178 180
    ((keep_interceptLeft 170 (by decide)).trans ((keep_dy 170 (by decide)).trans ((keep_dx 170 (by decide)).trans (at_x₁)))) ((keep_interceptLeft 178 (by decide)).trans (val_dy))
  obtain ⟨s5,run_bias,heap_bias,val_bias,keep_bias⟩ := binary_step s4 .sub 179 180 179
    ((keep_interceptRight 179 (by decide)).trans (val_interceptLeft)) (val_interceptRight)
  refine ⟨s5,by simp only [edgeBasis,Script.exec,Option.bind_some,run_dx,run_dy,run_interceptLeft,run_interceptRight,run_bias],
    heap_bias.trans (heap_interceptRight.trans (heap_interceptLeft.trans (heap_dy.trans (heap_dx)))),?_,
    (keep_bias 177 (by decide)).trans ((keep_interceptRight 177 (by decide)).trans ((keep_interceptLeft 177 (by decide)).trans ((keep_dy 177 (by decide)).trans (val_dx)))),
    (keep_bias 178 (by decide)).trans ((keep_interceptRight 178 (by decide)).trans ((keep_interceptLeft 178 (by decide)).trans (val_dy))),
    val_bias⟩
  intro j low
  have ne (r : Reg) (bound : 177≤r.val) : j≠r := fun eq => (low.trans_le bound).ne (congrArg Fin.val eq)
  exact (keep_bias j (ne 179 (by decide))).trans ((keep_interceptRight j (ne 180 (by decide))).trans ((keep_interceptLeft j (ne 179 (by decide))).trans ((keep_dy j (ne 178 (by decide))).trans ((keep_dx j (ne 177 (by decide)))))))

def crossPair : Code :=
  .seq (assign (.arithmetic .mul 178 176 181)) <|
  .seq (assign (.arithmetic .mul 174 177 182)) <|
  .seq (assign (.arithmetic .sub 181 182 181)) <|
  .seq (assign (.arithmetic .mul 175 177 182)) <|
  .seq (assign (.arithmetic .mul 179 176 180)) (assign (.arithmetic .sub 182 180 182))

private theorem crossPair_exec (s : Mem) {slope intercept den dx dy bias : ℝ}
    (at_slope : s.reg 174=.scalar slope)
    (at_intercept : s.reg 175=.scalar intercept)
    (at_den : s.reg 176=.scalar den)
    (at_dx : s.reg 177=.scalar dx)
    (at_dy : s.reg 178=.scalar dy)
    (at_bias : s.reg 179=.scalar bias)
    : ∃t,crossPair.exec s=some t ∧ t.heap=s.heap ∧ Below s t 180 ∧
      t.reg 181=.scalar (dy*den-slope*dx) ∧ t.reg 182=.scalar (intercept*dx-bias*den) := by
  obtain ⟨s1,run_detLeft,heap_detLeft,val_detLeft,keep_detLeft⟩ := binary_step s .mul 178 176 181
    (at_dy) (at_den)
  obtain ⟨s2,run_detRight,heap_detRight,val_detRight,keep_detRight⟩ := binary_step s1 .mul 174 177 182
    ((keep_detLeft 174 (by decide)).trans (at_slope)) ((keep_detLeft 177 (by decide)).trans (at_dx))
  obtain ⟨s3,run_det,heap_det,val_det,keep_det⟩ := binary_step s2 .sub 181 182 181
    ((keep_detRight 181 (by decide)).trans (val_detLeft)) (val_detRight)
  obtain ⟨s4,run_topLeft,heap_topLeft,val_topLeft,keep_topLeft⟩ := binary_step s3 .mul 175 177 182
    ((keep_det 175 (by decide)).trans ((keep_detRight 175 (by decide)).trans ((keep_detLeft 175 (by decide)).trans (at_intercept)))) ((keep_det 177 (by decide)).trans ((keep_detRight 177 (by decide)).trans ((keep_detLeft 177 (by decide)).trans (at_dx))))
  obtain ⟨s5,run_topRight,heap_topRight,val_topRight,keep_topRight⟩ := binary_step s4 .mul 179 176 180
    ((keep_topLeft 179 (by decide)).trans ((keep_det 179 (by decide)).trans ((keep_detRight 179 (by decide)).trans ((keep_detLeft 179 (by decide)).trans (at_bias))))) ((keep_topLeft 176 (by decide)).trans ((keep_det 176 (by decide)).trans ((keep_detRight 176 (by decide)).trans ((keep_detLeft 176 (by decide)).trans (at_den)))))
  obtain ⟨s6,run_top,heap_top,val_top,keep_top⟩ := binary_step s5 .sub 182 180 182
    ((keep_topRight 182 (by decide)).trans (val_topLeft)) (val_topRight)
  refine ⟨s6,by simp only [crossPair,Script.exec,Option.bind_some,run_detLeft,run_detRight,run_det,run_topLeft,run_topRight,run_top],
    heap_top.trans (heap_topRight.trans (heap_topLeft.trans (heap_det.trans (heap_detRight.trans (heap_detLeft))))),?_,
    (keep_top 181 (by decide)).trans ((keep_topRight 181 (by decide)).trans ((keep_topLeft 181 (by decide)).trans (val_det))),
    val_top⟩
  intro j low
  have ne (r : Reg) (bound : 180≤r.val) : j≠r := fun eq => (low.trans_le bound).ne (congrArg Fin.val eq)
  exact (keep_top j (ne 182 (by decide))).trans ((keep_topRight j (ne 180 (by decide))).trans ((keep_topLeft j (ne 182 (by decide))).trans ((keep_det j (ne 181 (by decide))).trans ((keep_detRight j (ne 182 (by decide))).trans ((keep_detLeft j (ne 181 (by decide))))))))

def crossColumn : Code :=
  .seq (assign (.arithmetic .mul 181 181 183)) <|
  .seq (assign (.arithmetic .mul 182 181 184)) <|
  .seq (assign (.arithmetic .mul 170 183 185)) (assign (.arithmetic .mul 172 183 186))

private theorem crossColumn_exec (s : Mem) {left right det top : ℝ}
    (at_left : s.reg 170=.scalar left)
    (at_right : s.reg 172=.scalar right)
    (at_det : s.reg 181=.scalar det)
    (at_top : s.reg 182=.scalar top)
    : ∃t,crossColumn.exec s=some t ∧ t.heap=s.heap ∧ Below s t 183 ∧
      t.reg 183=.scalar (det*det) ∧ t.reg 184=.scalar (top*det) ∧ t.reg 185=.scalar (left*(det*det)) ∧ t.reg 186=.scalar (right*(det*det)) := by
  obtain ⟨s1,run_scale,heap_scale,val_scale,keep_scale⟩ := binary_step s .mul 181 181 183
    (at_det) (at_det)
  obtain ⟨s2,run_column,heap_column,val_column,keep_column⟩ := binary_step s1 .mul 182 181 184
    ((keep_scale 182 (by decide)).trans (at_top)) ((keep_scale 181 (by decide)).trans (at_det))
  obtain ⟨s3,run_lo,heap_lo,val_lo,keep_lo⟩ := binary_step s2 .mul 170 183 185
    ((keep_column 170 (by decide)).trans ((keep_scale 170 (by decide)).trans (at_left))) ((keep_column 183 (by decide)).trans (val_scale))
  obtain ⟨s4,run_hi,heap_hi,val_hi,keep_hi⟩ := binary_step s3 .mul 172 183 186
    ((keep_lo 172 (by decide)).trans ((keep_column 172 (by decide)).trans ((keep_scale 172 (by decide)).trans (at_right)))) ((keep_lo 183 (by decide)).trans ((keep_column 183 (by decide)).trans (val_scale)))
  refine ⟨s4,by simp only [crossColumn,Script.exec,Option.bind_some,run_scale,run_column,run_lo,run_hi],
    heap_hi.trans (heap_lo.trans (heap_column.trans (heap_scale))),?_,
    (keep_hi 183 (by decide)).trans ((keep_lo 183 (by decide)).trans ((keep_column 183 (by decide)).trans (val_scale))),
    (keep_hi 184 (by decide)).trans ((keep_lo 184 (by decide)).trans (val_column)),
    (keep_hi 185 (by decide)).trans (val_lo),
    val_hi⟩
  intro j low
  have ne (r : Reg) (bound : 183≤r.val) : j≠r := fun eq => (low.trans_le bound).ne (congrArg Fin.val eq)
  exact (keep_hi j (ne 186 (by decide))).trans ((keep_lo j (ne 185 (by decide))).trans ((keep_column j (ne 184 (by decide))).trans ((keep_scale j (ne 183 (by decide))))))

def crossHeight : Code :=
  .seq (assign (.arithmetic .mul 184 176 187)) <|
  .seq (assign (.arithmetic .mul 174 184 188)) <|
  .seq (assign (.arithmetic .mul 175 183 191)) <|
  .seq (assign (.arithmetic .add 188 191 188)) (assign (.arithmetic .mul 183 176 189))

private theorem crossHeight_exec (s : Mem) {slope intercept den scale column : ℝ}
    (at_slope : s.reg 174=.scalar slope)
    (at_intercept : s.reg 175=.scalar intercept)
    (at_den : s.reg 176=.scalar den)
    (at_scale : s.reg 183=.scalar scale)
    (at_column : s.reg 184=.scalar column)
    : ∃t,crossHeight.exec s=some t ∧ t.heap=s.heap ∧ Below s t 187 ∧
      t.reg 187=.scalar (column*den) ∧ t.reg 188=.scalar (slope*column+intercept*scale) ∧ t.reg 189=.scalar (scale*den) := by
  obtain ⟨s1,run_x,heap_x,val_x,keep_x⟩ := binary_step s .mul 184 176 187
    (at_column) (at_den)
  obtain ⟨s2,run_ySlope,heap_ySlope,val_ySlope,keep_ySlope⟩ := binary_step s1 .mul 174 184 188
    ((keep_x 174 (by decide)).trans (at_slope)) ((keep_x 184 (by decide)).trans (at_column))
  obtain ⟨s3,run_offset,heap_offset,val_offset,keep_offset⟩ := binary_step s2 .mul 175 183 191
    ((keep_ySlope 175 (by decide)).trans ((keep_x 175 (by decide)).trans (at_intercept))) ((keep_ySlope 183 (by decide)).trans ((keep_x 183 (by decide)).trans (at_scale)))
  obtain ⟨s4,run_y,heap_y,val_y,keep_y⟩ := binary_step s3 .add 188 191 188
    ((keep_offset 188 (by decide)).trans (val_ySlope)) (val_offset)
  obtain ⟨s5,run_d,heap_d,val_d,keep_d⟩ := binary_step s4 .mul 183 176 189
    ((keep_y 183 (by decide)).trans ((keep_offset 183 (by decide)).trans ((keep_ySlope 183 (by decide)).trans ((keep_x 183 (by decide)).trans (at_scale))))) ((keep_y 176 (by decide)).trans ((keep_offset 176 (by decide)).trans ((keep_ySlope 176 (by decide)).trans ((keep_x 176 (by decide)).trans (at_den)))))
  refine ⟨s5,by simp only [crossHeight,Script.exec,Option.bind_some,run_x,run_ySlope,run_offset,run_y,run_d],
    heap_d.trans (heap_y.trans (heap_offset.trans (heap_ySlope.trans (heap_x)))),?_,
    (keep_d 187 (by decide)).trans ((keep_y 187 (by decide)).trans ((keep_offset 187 (by decide)).trans ((keep_ySlope 187 (by decide)).trans (val_x)))),
    (keep_d 188 (by decide)).trans (val_y),
    val_d⟩
  intro j low
  have ne (r : Reg) (bound : 187≤r.val) : j≠r := fun eq => (low.trans_le bound).ne (congrArg Fin.val eq)
  exact (keep_d j (ne 189 (by decide))).trans ((keep_y j (ne 188 (by decide))).trans ((keep_offset j (ne 191 (by decide))).trans ((keep_ySlope j (ne 188 (by decide))).trans ((keep_x j (ne 187 (by decide)))))))

private theorem load_cross_inputs (s : Mem) (a b : Cell) (k : Shortcut) (addr : Shortcut→ℕ)
    (left : s.reg 154=.ptr a.addr) (right : s.reg 155=.ptr b.addr) (owner : s.reg 168=.ptr (addr k))
    (ldata : HasPayload s.heap a) (rdata : HasPayload s.heap b) (eqs : Equation s.heap addr k) :
    ∃t,crossInputs.exec s=some t ∧ t.heap=s.heap ∧ Below s t 170 ∧
      t.reg 170=.scalar a.point.1 ∧ t.reg 171=.scalar a.point.2 ∧ t.reg 172=.scalar b.point.1 ∧ t.reg 173=.scalar b.point.2 ∧
      t.reg 174=.scalar (slope k) ∧ t.reg 175=.scalar (intercept k) ∧ t.reg 176=.scalar (denominator k) := by
  let px := (s.put 170 (.ptr a.base)).put 170 (.scalar a.point.1)
  let py := (px.put 171 (.ptr a.base)).put 171 (.scalar a.point.2)
  let qx := (py.put 172 (.ptr b.base)).put 172 (.scalar b.point.1)
  let qy := (qx.put 173 (.ptr b.base)).put 173 (.scalar b.point.2)
  let dy := qy.put 174 (.scalar (slope k))
  let bias := dy.put 175 (.scalar (intercept k))
  let den := bias.put 176 (.scalar (denominator k))
  have px_ : (getX 154 170).exec s=some px := getX_exec ldata left
  have py_ : (getY 154 171).exec px=some py := getY_exec ldata left
  have qx_ : (getX 155 172).exec py=some qx := getX_exec rdata right
  have qy_ : (getY 155 173).exec qx=some qy := getY_exec rdata right
  have dy_ : (load 168 0 174 : Code).exec qy=some dy := read_exec (show qy.reg 168=.ptr (addr k) from owner) eqs.slope
  have bias_ : (load 168 4 175 : Code).exec dy=some bias := read_exec (show dy.reg 168=.ptr (addr k) from owner) eqs.intercept
  have den_ : (load 168 5 176 : Code).exec bias=some den := read_exec (show bias.reg 168=.ptr (addr k) from owner) eqs.denom
  have input : crossInputs.exec s=some den := by simp only [crossInputs,Script.exec,px_,Option.bind_some,py_,qx_,qy_,dy_,bias_,den_]
  refine ⟨den,input,rfl,?_,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  intro q low
  have saved (a : Mem) (z : Reg) (word : Word) (big : 170≤z.val) : (a.put z word).reg q=a.reg q :=
    Function.update_of_ne (fun eq => (low.trans_le big).ne (congrArg Fin.val eq)) ..
  calc
    den.reg q = bias.reg q := saved _ 176 _ (by decide)
    _ = dy.reg q := saved _ 175 _ (by decide)
    _ = qy.reg q := saved _ 174 _ (by decide)
    _ = qx.reg q := (saved _ 173 _ (by decide)).trans (saved _ 173 _ (by decide))
    _ = py.reg q := (saved _ 172 _ (by decide)).trans (saved _ 172 _ (by decide))
    _ = px.reg q := (saved _ 171 _ (by decide)).trans (saved _ 171 _ (by decide))
    _ = s.reg q := (saved _ 170 _ (by decide)).trans (saved _ 170 _ (by decide))

def crossFlag : Code := .branch (.less 185 184) (.branch (.less 184 186) (set 190 1) (set 190 0)) (set 190 0)
def crossProgram : Code :=
  .seq crossInputs <| .seq edgeBasis <| .seq crossPair <| .seq crossColumn <| .seq crossHeight crossFlag

private theorem crossing_flag (s : Mem) (e : Edge) (k : Shortcut)
    (lo : s.reg 185=.scalar (e.l.1*(cutPair e k).denom)) (hi : s.reg 186=.scalar (e.r.1*(cutPair e k).denom))
    (num : s.reg 184=.scalar (cutPair e k).num) :
    ∃t,crossFlag.exec s=some t ∧ t.heap=s.heap ∧ Below s t 190 ∧
      t.reg 190=.scalar (if (e.cross k).isSome then 1 else 0) := by
  let v := cutPair e k
  let t := s.put 190 (.scalar (if acceptsCut e k then 1 else 0))
  have test : acceptsCut e k ↔ e.l.1*v.denom<v.num ∧ v.num<e.r.1*v.denom := Iff.rfl
  have flag : crossFlag.exec s=some t := by
    by_cases a : e.l.1*v.denom<v.num <;> by_cases b : v.num<e.r.1*v.denom <;>
      simp [crossFlag,Script.exec,Comparison.target,lo,hi,num,←show v=cutPair e k from rfl,a,b,t,test,BridgeCode.set,assign,Atom.exec,Assignment.eval]
  have accepted : acceptsCut e k ↔ (e.cross k).isSome=true := (accepts_cut e k).trans Option.isSome_iff_exists.symm
  refine ⟨t,flag,rfl,fun j low => Function.update_of_ne (by intro eq;subst j;contradiction) ..,?_⟩
  simp [t,Store.put,accepted]

/-- A nonzero flag is equivalent to the strict geometric crossing, including
both orientations, parallel supports and endpoint coincidences. -/
theorem cross_exec (s : Mem) (a b : Cell) (k : Shortcut) (addr : Shortcut→ℕ)
    (left : s.reg 154=.ptr a.addr) (right : s.reg 155=.ptr b.addr) (owner : s.reg 168=.ptr (addr k))
    (ldata : HasPayload s.heap a) (rdata : HasPayload s.heap b) (eqs : Equation s.heap addr k) :
    let e : Edge := ⟨a.point,b.point⟩
    ∃t,crossProgram.exec s=some t ∧ t.heap=s.heap ∧
      t.reg 190=.scalar (if (e.cross k).isSome then 1 else 0) ∧
      (∀p∈e.cross k,∃v : RayScan.Homogeneous,v.At p ∧ t.reg 187=.scalar v.x ∧ t.reg 188=.scalar v.y ∧ t.reg 189=.scalar v.d) ∧
      ∀q : Reg,q.val<170 → t.reg q=s.reg q := by
  let e : Edge := ⟨a.point,b.point⟩
  let v := cutPair e k
  obtain ⟨u,load_,heapU,keepU,ax,ay,bx,by_,slope_,intercept_,den_⟩ :=
    load_cross_inputs s a b k addr left right owner ldata rdata eqs
  obtain ⟨w,basis_,heapW,keepW,dx,dy,bias⟩ := edgeBasis_exec u ax ay bx by_
  obtain ⟨c,pair_,heapC,keepC,det,top⟩ := crossPair_exec w
    ((keepW 174 (by decide)).trans slope_) ((keepW 175 (by decide)).trans intercept_) ((keepW 176 (by decide)).trans den_) dx dy bias
  have X : c.reg 170=.scalar a.point.1 := (keepC 170 (by decide)).trans ((keepW 170 (by decide)).trans ax)
  have Y : c.reg 172=.scalar b.point.1 := (keepC 172 (by decide)).trans ((keepW 172 (by decide)).trans bx)
  have det' : c.reg 181=.scalar v.det := det
  have coeff : intercept k=EdgePair.bias k.left k.right := by
    unfold intercept denominator slope EdgePair.bias EdgePair.dx EdgePair.dy
    rw [mul_comm (k.right.2-k.left.2) k.left.1]
  have top' : c.reg 182=.scalar v.top := by rw [coeff] at top;exact top
  obtain ⟨d,col_,heapD,keepD,den,num,lo,hi⟩ := crossColumn_exec c X Y det' top'
  have below (i : Reg) (h : i.val<177) : d.reg i=u.reg i :=
    (keepD i (by omega)).trans ((keepC i (by omega)).trans (keepW i h))
  obtain ⟨n,height_,heapN,keepN,nx,ny,nd⟩ := crossHeight_exec d
    ((below 174 (by decide)).trans slope_) ((below 175 (by decide)).trans intercept_) ((below 176 (by decide)).trans den_) den num
  obtain ⟨t,flag_,heapT,keepT,flag⟩ := crossing_flag n e k
    ((keepN 185 (by decide)).trans lo) ((keepN 186 (by decide)).trans hi) ((keepN 184 (by decide)).trans num)
  have ex : crossProgram.exec s=some t := by
    simp only [crossProgram,Script.exec,load_,Option.bind_some,basis_,pair_,col_,height_,flag_]
  refine ⟨t,ex,heapT.trans (heapN.trans (heapD.trans (heapC.trans (heapW.trans heapU)))),flag,?_,?_⟩
  · intro p hit
    exact ⟨crossingPoint e k,(crossing_point hit).2,(keepT 187 (by decide)).trans nx,
      (keepT 188 (by decide)).trans ny,(keepT 189 (by decide)).trans nd⟩
  · intro j low
    exact (keepT j (by omega)).trans ((keepN j (by omega)).trans ((below j (by omega)).trans (keepU j low)))

theorem cross_program (s : Mem) (a b : Cell) (k : Shortcut) (addr : Shortcut→ℕ)
    (left : s.reg 154=.ptr a.addr) (right : s.reg 155=.ptr b.addr) (owner : s.reg 168=.ptr (addr k))
    (ldata : HasPayload s.heap a) (rdata : HasPayload s.heap b) (eqs : Equation s.heap addr k) :
    let e : Edge := ⟨a.point,b.point⟩
    ∃t,(crossProgram.code 5).Runs s t crossProgram.cost s.size ∧ t.heap=s.heap ∧
      t.reg 190=.scalar (if (e.cross k).isSome then 1 else 0) ∧
      (∀p∈e.cross k,∃v : RayScan.Homogeneous,v.At p ∧ t.reg 187=.scalar v.x ∧ t.reg 188=.scalar v.y ∧ t.reg 189=.scalar v.d) ∧
      ∀q : Reg,q.val<170 → t.reg q=s.reg q := by
  obtain ⟨t,run,heap,flag,coordinates,frame⟩ := cross_exec s a b k addr left right owner ldata rdata eqs
  exact ⟨t,(crossProgram.sound 5 run).1,heap,flag,coordinates,frame⟩

end DCH.Merger.Physical.PaperReplace.ClippedLookup
