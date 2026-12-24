module

public import DCH.Merger.Machine.ClippedCrossingProgram
import Mathlib.Tactic

/-! Read both endpoint owners from the public source occurrences and compute
the possible interior intersections of the edge. Each optional result has
a presence flag and, on a hit, three homogeneous coordinates. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace.ClippedLookup
open PointerMachine FingerTree.Code BridgeCode SourceSplice Overlay SpliceView SharedHandle
open scoped Classical

def edgeOwner (side : Bool) (src : Reg) : Code :=
  .seq (load src 2 168) <| .seq (load 168 7 168) <| .seq (load 168 8 168) <|
  .seq (load 168 (sourceField side) 168) (load 168 1 168)

theorem edge_owner_exec (s : Mem) {side c m addr} (end_ : EdgeEnd s.heap side c m addr)
    (src : Reg) (ptr : s.reg src=.ptr c.addr) :
    ∃t,(edgeOwner side src).exec s=some t ∧ t.heap=s.heap ∧ t.reg 168=name (m.owner.map addr) ∧
      ∀j : Reg,j≠168 → t.reg j=s.reg j := by
  let row := end_.attached
  let a := s.put 168 (.ptr end_.publicId)
  let b := a.put 168 (.ptr row.room)
  let c' := b.put 168 (.ptr row.book)
  let d := c'.put 168 (.ptr row.record)
  let t := d.put 168 (name (m.owner.map addr))
  have e₁ : (load src 2 168 : Code).exec s=some a := read_exec ptr end_.handle
  have e₂ : (load 168 7 168 : Code).exec a=some b := read_exec rfl row.root
  have e₃ : (load 168 8 168 : Code).exec b=some c' := read_exec rfl row.ptr
  have e₄ : (load 168 (sourceField side) 168 : Code).exec c'=some d := read_exec rfl row.mark
  have e₅ : (load 168 1 168 : Code).exec d=some t := read_exec rfl row.owner
  refine ⟨t,by simp only [edgeOwner,Script.exec,e₁,Option.bind_some,e₂,e₃,e₄,e₅],rfl,rfl,?_⟩
  intro j ne
  simp [t,d,c',b,a,Store.put,ne]

def crossingFrom (side : Bool) (src : Reg) : Code :=
  .seq (edgeOwner side src) (.branch (.equal 168 5) (set 190 0) crossProgram)

structure HitRegs (s : Mem) (x y den flag : Reg) (o : Option Point) : Prop where
  present : s.reg flag=.scalar (if o.isSome then 1 else 0)
  coords : ∀p∈o,∃v : RayScan.Homogeneous,v.At p ∧ s.reg x=.scalar v.x ∧ s.reg y=.scalar v.y ∧ s.reg den=.scalar v.d

theorem crossing_from_exec (s : Mem) {side a b m n addr} (left : EdgeEnd s.heap side a m addr)
    (right : EdgeEnd s.heap side b n addr) (next : Bool)
    (pa : s.reg 154=.ptr a.addr) (pb : s.reg 155=.ptr b.addr) (nil_ : s.reg 5=.nil)
    (eqs : ∀k∈(if next then n else m).owner,Equation s.heap addr k) :
    let z := if next then n else m
    let e : Edge := ⟨m.p,n.p⟩
    ∃t,(crossingFrom side (if next then 155 else 154)).exec s=some t ∧ t.heap=s.heap ∧
      HitRegs t 187 188 189 190 (z.owner.bind e.cross) ∧ ∀j : Reg,j.val<168 → t.reg j=s.reg j := by
  let z := if next then n else m
  let src : Reg := if next then 155 else 154
  have lookup : ∃u,(edgeOwner side src).exec s=some u ∧ u.heap=s.heap ∧ u.reg 168=name (z.owner.map addr) ∧
      ∀j : Reg,j≠168 → u.reg j=s.reg j := by
    cases next
    · exact edge_owner_exec s left 154 pa
    · exact edge_owner_exec s right 155 pb
  obtain ⟨u,get,heap,owner,base⟩ := lookup
  have zero := (base 5 (by decide)).trans nil_
  have keep (i : Reg) (low : i.val<168) : u.reg i=s.reg i := base _ (by intro h;subst i;contradiction)
  change ∃t,(crossingFrom side src).exec s=some t ∧ _ ∧ HitRegs t _ _ _ _ (z.owner.bind _) ∧ _
  cases own : z.owner with
  | none =>
    have null : u.reg 168=.nil := by simpa [own,name] using owner
    let t := u.put 190 (.scalar 0)
    refine ⟨t,by simp [crossingFrom,Script.exec,get,Comparison.target,null,zero,BridgeCode.set,assign,Atom.exec,Assignment.eval,t],
      heap,⟨rfl,by simp⟩,?_⟩
    intro j low
    have ne : j≠190 := fun h => by subst j;contradiction
    exact (Function.update_of_ne ne ..).trans (keep j low)
  | some k =>
    have ptr : u.reg 168=.ptr (addr k) := by simpa [own,name] using owner
    obtain ⟨t,cross,heap',flag,coordinates,safe⟩ := cross_exec u a b k addr
      ((base 154 (by decide)).trans pa) ((base 155 (by decide)).trans pb) ptr
      (heap ▸ left.payload) (heap ▸ right.payload) (heap ▸ eqs k own)
    refine ⟨t,by simp [crossingFrom,Script.exec,get,Comparison.target,ptr,zero,cross],heap'.trans heap,?_,?_⟩
    · simpa only [Option.bind_some,left.point,right.point] using
        (show HitRegs t 187 188 189 190 ((Edge.mk a.point b.point).cross k) from ⟨flag,coordinates⟩)
    · exact fun j low => (safe j (by omega)).trans (keep j low)

theorem HitRegs.copy {s t : Mem} {x y den flag : Reg} {o : Option Point} (h : HitRegs s x y den flag o)
    (hx : t.reg x=s.reg x) (hy : t.reg y=s.reg y) (hd : t.reg den=s.reg den) (hf : t.reg flag=s.reg flag) :
    HitRegs t x y den flag o :=
  ⟨hf.trans h.present,fun p mem => by obtain ⟨v,at_,ax,ay,ad⟩ := h.coords p mem;exact ⟨v,at_,hx.trans ax,hy.trans ay,hd.trans ad⟩⟩

def saveFirstHit : Code :=
  .seq (assign (.copy 187 150)) <| .seq (assign (.copy 188 151)) <|
  .seq (assign (.copy 189 152)) (assign (.copy 190 153))

private theorem save_first_hit (s : Mem) {o : Option Point} (h : HitRegs s 187 188 189 190 o) :
    ∃t,saveFirstHit.exec s=some t ∧ t.heap=s.heap ∧ HitRegs t 150 151 152 153 o ∧
      ∀i : Reg,i∉[150,151,152,153] → t.reg i=s.reg i := by
  let t := (((s.put 150 (s.reg 187)).put 151 (s.reg 188)).put 152 (s.reg 189)).put 153 (s.reg 190)
  refine ⟨t,rfl,rfl,⟨h.present,fun p m => h.coords p m⟩,?_⟩
  intro i ne
  simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at ne
  simp [t,Store.put,ne]

def reversedCrossings : Option Point → Option Point → Bool
  | some p,some q => decide (q.1<p.1)
  | _,_ => false

/-- Ties preserve the left owner's sample first, as in `sortPair`. -/
theorem order_crossings (l r : Option Point) :
    (if reversedCrossings l r then r.toList++l.toList else l.toList++r.toList)=sortPair l r := by
  cases l <;> cases r <;> simp [reversedCrossings,sortPair]
  split <;> split <;> simp_all
  linarith

def orderHits : Code :=
  .branch (.equal 153 19) (set 169 0) <| .branch (.equal 190 19) (set 169 0) <|
  .seq (assign (.arithmetic .mul 187 152 170)) <| .seq (assign (.arithmetic .mul 150 189 171)) <|
  .branch (.less 170 171) (set 169 1) (set 169 0)

private theorem order_hits (s : Mem) {l r : Option Point} (a : HitRegs s 150 151 152 153 l)
    (b : HitRegs s 187 188 189 190 r) (zero : s.reg 19=.scalar 0) :
    ∃t,orderHits.exec s=some t ∧ t.heap=s.heap ∧ t.reg 169=.scalar (if reversedCrossings l r then 1 else 0) ∧
      ∀i : Reg,i∉[169,170,171] → t.reg i=s.reg i := by
  have absent (ex : (Comparison.equal 153 19).target s=some true ∨
      (Comparison.equal 153 19).target s=some false ∧ (Comparison.equal 190 19).target s=some true) :
      orderHits.exec s=some (s.put 169 (.scalar 0)) := by
    rcases ex with e|⟨e,f⟩
    · simp [orderHits,Script.exec,e,BridgeCode.set,assign,Atom.exec,Assignment.eval]
    · simp [orderHits,Script.exec,e,f,BridgeCode.set,assign,Atom.exec,Assignment.eval]
  have keep (j : Reg) (h : j∉([169,170,171] : List Reg)) : j≠169 := fun e => h (List.mem_cons.mpr (.inl e))
  cases l with
  | none =>
    have off : (Comparison.equal 153 19).target s=some true := by simp [Comparison.target,a.present,zero]
    exact ⟨_,absent (.inl off),rfl,rfl,fun j h => Function.update_of_ne (keep j h) ..⟩
  | some p =>
    have on : (Comparison.equal 153 19).target s=some false := by norm_num [Comparison.target,a.present,zero]
    cases r with
    | none =>
      have off : (Comparison.equal 190 19).target s=some true := by simp [Comparison.target,b.present,zero]
      exact ⟨_,absent (.inr ⟨on,off⟩),rfl,rfl,fun j h => Function.update_of_ne (keep j h) ..⟩
    | some q =>
      have on' : (Comparison.equal 190 19).target s=some false := by norm_num [Comparison.target,b.present,zero]
      obtain ⟨v,vp,xv,_,dv⟩ := a.coords p rfl
      obtain ⟨w,wq,xw,_,dw⟩ := b.coords q rfl
      let left := s.put 170 (.scalar (w.x*v.d))
      let right := left.put 171 (.scalar (v.x*w.d))
      let t := right.put 169 (.scalar (if q.1<p.1 then 1 else 0))
      have e : (assign (.arithmetic .mul 187 152 170) : Code).exec s=some left := by
        simp [left,assign,Script.exec,Atom.exec,Assignment.eval,xw,dv,Arithmetic.eval]
      have f : (assign (.arithmetic .mul 150 189 171) : Code).exec left=some right := by
        simp [right,left,Store.put,Function.update,assign,Script.exec,Atom.exec,Assignment.eval,xv,dw,Arithmetic.eval]
      have lt : w.x*v.d<v.x*w.d ↔ q.1<p.1 := by
        rw [wq.2.1,vp.2.1,mul_assoc,mul_assoc,mul_comm w.d v.d,mul_lt_mul_iff_left₀ (mul_pos vp.1 wq.1)]
      have test : (Comparison.less 170 171).target right=some (decide (q.1<p.1)) := by
        simp [Comparison.target,right,left,Store.put,Function.update,lt]
      refine ⟨t,?_,rfl,by simp [t,Store.put,reversedCrossings],?_⟩
      · simp only [orderHits,Script.exec,on,on',Bool.false_eq_true,↓reduceIte,Option.bind_some,e,f,test]
        by_cases h : q.1<p.1 <;> simp [h,t,BridgeCode.set,assign,Script.exec,Atom.exec,Assignment.eval]
      · intro j outside
        simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at outside
        simp [t,right,left,Store.put,outside]

def edgeHits (side : Bool) : Code :=
  .seq (crossingFrom side 154) <| .seq saveFirstHit <| .seq (crossingFrom side 155) orderHits

/-- The two endpoint lookups, two strict intersection tests and ordering
comparison execute from the public physical source cells. Work is bounded
by one fixed program for each edge, including parallel and coincident cases. -/
theorem edge_hits (s : Mem) {side a b m n addr} (left : EdgeEnd s.heap side a m addr)
    (right : EdgeEnd s.heap side b n addr) (pa : s.reg 154=.ptr a.addr) (pb : s.reg 155=.ptr b.addr)
    (nil_ : s.reg 5=.nil) (zero : s.reg 19=.scalar 0)
    (eqs : ∀k,m.owner=some k ∨ n.owner=some k → Equation s.heap addr k) :
    let e : Edge := ⟨m.p,n.p⟩
    let l := m.owner.bind e.cross
    let r := n.owner.bind e.cross
    ∃t,(edgeHits side).exec s=some t ∧ t.heap=s.heap ∧ HitRegs t 150 151 152 153 l ∧ HitRegs t 187 188 189 190 r ∧
      t.reg 169=.scalar (if reversedCrossings l r then 1 else 0) ∧
      ∀i : Reg,i.val<168 → i∉[150,151,152,153] → t.reg i=s.reg i := by
  obtain ⟨u,one,heap₁,l,keep₁⟩ := crossing_from_exec s left right false pa pb nil_ fun k m => eqs k (.inl m)
  obtain ⟨v,save,heap₂,held,keep₂⟩ := save_first_hit u l
  have hv : v.heap=s.heap := heap₂.trans heap₁
  have carried (i : Reg) (low : i.val<168) (off : i∉[150,151,152,153]) := (keep₂ i off).trans (keep₁ i low)
  obtain ⟨w,two,heap₃,r,keep₃⟩ := crossing_from_exec v (hv ▸ left) (hv ▸ right) true
    ((carried 154 (by decide) (by decide)).trans pa) ((carried 155 (by decide) (by decide)).trans pb)
    ((carried 5 (by decide) (by decide)).trans nil_) fun k m => hv ▸ eqs k (.inr m)
  have stored := held.copy (keep₃ _ (by decide)) (keep₃ _ (by decide)) (keep₃ _ (by decide)) (keep₃ _ (by decide))
  obtain ⟨t,order,heap₄,flag,keep₄⟩ := order_hits w stored r ((keep₃ _ (by decide)).trans ((carried _ (by decide) (by decide)).trans zero))
  change (crossingFrom side 154).exec s=some u at one
  change (crossingFrom side 155).exec v=some w at two
  refine ⟨t,by simp only [edgeHits,Script.exec,one,Option.bind_some,save,two,order],heap₄.trans (heap₃.trans hv),
    stored.copy (keep₄ _ (by decide)) (keep₄ _ (by decide)) (keep₄ _ (by decide)) (keep₄ _ (by decide)),
    r.copy (keep₄ _ (by decide)) (keep₄ _ (by decide)) (keep₄ _ (by decide)) (keep₄ _ (by decide)),flag,?_⟩
  intro i low safe
  have off : i∉([169,170,171] : List Reg) := by
    intro h;simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl <;> contradiction
  exact (keep₄ i off).trans ((keep₃ i low).trans (carried i low safe))

end DCH.Merger.Physical.PaperReplace.ClippedLookup
