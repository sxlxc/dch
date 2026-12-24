module

public import DCH.Merger.Machine.ClippedScanDecision
import Mathlib.Tactic

/-! Fetch the adjacent clipped stack vertices for a left insertion. A missing
second vertex is handled by the same fixed code as a complete triple. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace.ClippedLookup.HullScan
open PointerMachine FingerTree.Code BridgeCode SourceSplice Overlay
open scoped Classical

def triple (src x y d : Reg) : Code := .seq (load src 3 x) <| .seq (load src 4 y) (load src 5 d)

theorem triple_exec (s : Mem) {i p} (sample : Sample s.heap i p) (src x y d : Reg)
    (ptr : s.reg src=.ptr i) (sx : src≠x) (sy : src≠y) (xy : x≠y) (xd : x≠d) (yd : y≠d) :
    ∃ (t : Mem) (v : HPoint),(triple src x y d).exec s=some t ∧ t.heap=s.heap ∧ v.At p ∧
      t.reg x=.scalar v.x ∧ t.reg y=.scalar v.y ∧ t.reg d=.scalar v.d ∧ ∀j : Reg,j≠x → j≠y → j≠d → t.reg j=s.reg j := by
  obtain ⟨v,at_,ax,ay,ad⟩ := sample
  let a := s.put x (.scalar v.x)
  let b := a.put y (.scalar v.y)
  let t := b.put d (.scalar v.d)
  have px : (load src 3 x : Code).exec s=some a := read_exec ptr ax
  have py : (load src 4 y : Code).exec a=some b := read_exec ((Function.update_of_ne sx ..).trans ptr) ay
  have pd : (load src 5 d : Code).exec b=some t := read_exec ((Function.update_of_ne sy ..).trans ((Function.update_of_ne sx ..).trans ptr)) ad
  refine ⟨t,v,by simp only [triple,Script.exec,px,Option.bind_some,py,pd],rfl,at_,by simp [t,b,a,Store.put,xy,xd],
    by simp [t,b,Store.put,yd],by simp [t,Store.put],?_⟩
  intro j hx hy hd
  simp [t,b,a,Store.put,hx,hy,hd]

def readOperands : Code := .seq (triple 160 150 151 152) <| .seq (triple 161 153 154 155) (triple 159 156 157 158)

private theorem read_operands (s : Mem) {i j k p q r} (a : Sample s.heap i p) (b : Sample s.heap j q) (c : Sample s.heap k r)
    (pa : s.reg 160=.ptr i) (pb : s.reg 161=.ptr j) (pc : s.reg 159=.ptr k) :
    ∃ (t : Mem) (x y z : HPoint),readOperands.exec s=some t ∧ t.heap=s.heap ∧ x.At p ∧ y.At q ∧ z.At r ∧
      Encoded t (coords x y z) ∧ ∀n : Reg,n.val<150 ∨ 159≤n.val → t.reg n=s.reg n := by
  obtain ⟨u,x,one,h₁,hp,px,py,pd,keep₁⟩ := triple_exec s a 160 150 151 152 pa (by decide) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨v,y,two,h₂,hq,qx,qy,qd,keep₂⟩ := triple_exec u (h₁ ▸ b) 161 153 154 155
    ((keep₁ _ (by decide) (by decide) (by decide)).trans pb) (by decide) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨t,z,three,h₃,hr,rx,ry,rd,keep₃⟩ := triple_exec v (h₂ ▸ h₁ ▸ c) 159 156 157 158
    ((keep₂ _ (by decide) (by decide) (by decide)).trans ((keep₁ _ (by decide) (by decide) (by decide)).trans pc))
    (by decide) (by decide) (by decide) (by decide) (by decide)
  refine ⟨t,x,y,z,by simp only [readOperands,Script.exec,one,Option.bind_some,two,three],h₃.trans (h₂.trans h₁),hp,hq,hr,?_,?_⟩
  · intro k
    fin_cases k <;> first
      | exact rx | exact ry | exact rd
      | exact (keep₃ _ (by decide) (by decide) (by decide)).trans qx
      | exact (keep₃ _ (by decide) (by decide) (by decide)).trans qy
      | exact (keep₃ _ (by decide) (by decide) (by decide)).trans qd
      | exact (keep₃ _ (by decide) (by decide) (by decide)).trans ((keep₂ _ (by decide) (by decide) (by decide)).trans px)
      | exact (keep₃ _ (by decide) (by decide) (by decide)).trans ((keep₂ _ (by decide) (by decide) (by decide)).trans py)
      | exact (keep₃ _ (by decide) (by decide) (by decide)).trans ((keep₂ _ (by decide) (by decide) (by decide)).trans pd)
  · intro n outside
    have off (i : Fin 192) (lo : 150 ≤ i.val) (hi : i.val<159) : n≠i := fun eq => by subst n;omega
    exact (keep₃ _ (off _ (by decide) (by decide)) (off _ (by decide) (by decide)) (off _ (by decide) (by decide))).trans
      ((keep₂ _ (off _ (by decide) (by decide)) (off _ (by decide) (by decide)) (off _ (by decide) (by decide))).trans
        (keep₁ _ (off _ (by decide) (by decide)) (off _ (by decide) (by decide)) (off _ (by decide) (by decide))))

def HullRows (h : Storage) : List (ℕ × Point) → Prop
  | [] => True
  | (i,p)::rest => Sample h i p ∧ read h i 6=some (sampleHead rest) ∧ HullRows h rest

def peek : Code := .seq (load 161 6 162) <|
  .branch (.equal 162 5) (assign (.copy 161 159)) (assign (.copy 162 159))

private theorem peek_exec (s : Mem) {q : ℕ × Point} {qs} (hull : HullRows s.heap (q::qs))
    (top : s.reg 161=.ptr q.1) (nil_ : s.reg 5=.nil) :
    ∃t,peek.exec s=some t ∧ t.heap=s.heap ∧ t.reg 162=sampleHead qs ∧
      (∃k,t.reg 159=.ptr k ∧ Sample t.heap k ((qs.map Prod.snd).head?.getD q.2)) ∧
      ∀j : Reg,j≠159 → j≠162 → t.reg j=s.reg j := by
  let u := s.put 162 (sampleHead qs)
  have rd : (load 161 6 162 : Code).exec s=some u := read_exec top hull.2.1
  have next : u.reg 162=sampleHead qs := by simp [u,Store.put]
  have null : u.reg 5=.nil := nil_
  cases qs with
  | nil =>
    have test : (Comparison.equal 162 5).target u=some true := by simp [Comparison.target,next,null,sampleHead,name]
    have old : u.reg 161=.ptr q.1 := top
    exact ⟨u.put 159 (.ptr q.1),by simp [peek,Script.exec,rd,test,assign,Atom.exec,Assignment.eval,old],rfl,next,
      ⟨q.1,rfl,hull.1⟩,fun i a b => (Function.update_of_ne a ..).trans (Function.update_of_ne b ..)⟩
  | cons r rs =>
    have ptr : u.reg 162=.ptr r.1 := next
    have test : (Comparison.equal 162 5).target u=some false := by simp [Comparison.target,ptr,null]
    exact ⟨u.put 159 (.ptr r.1),by simp [peek,Script.exec,rd,test,assign,Atom.exec,Assignment.eval,ptr],rfl,next,
      ⟨r.1,rfl,hull.2.2.1⟩,fun i a b => (Function.update_of_ne a ..).trans (Function.update_of_ne b ..)⟩

def decision : Code :=
  .branch (.equal 161 5) (set 159 (tag .keep)) (.seq peek (.seq readOperands classify))

def stackAction (p : Point) : List (ℕ × Point)→Scan.Action
  | [] => .keep
  | q::qs => Scan.action p q.2 (qs.map Prod.snd)

/-- Return the same keep/pop/discard choice as the geometric hull scan.
The instruction budget includes every operand read. -/
theorem decide_stack (s : Mem) {i p stack} (source : Sample s.heap i p) (chain : HullRows s.heap stack)
    (current : s.reg 160=.ptr i) (top : s.reg 161=sampleHead stack) (nil_ : s.reg 5=.nil) (zero : s.reg 19=.scalar 0) :
    ∃t,decision.exec s=some t ∧ t.heap=s.heap ∧ t.reg 159=.scalar (tag (stackAction p stack)) ∧
      (∀q qs,stack=q::qs → t.reg 162=sampleHead qs) ∧
      ∀j : Reg,j.val<150 ∨ j=160 ∨ j=161 → t.reg j=s.reg j := by
  cases stack with
  | nil =>
    let t := s.put 159 (.scalar (tag .keep))
    have test : (Comparison.equal 161 5).target s=some true := by simp [Comparison.target,top,nil_,sampleHead,name]
    refine ⟨t,by simp [decision,Script.exec,test,BridgeCode.set,assign,Atom.exec,Assignment.eval,t],rfl,rfl,by simp,?_⟩
    intro j safe
    have off : j≠159 := by intro h;subst j;rcases safe with h|h|h <;> contradiction
    exact Function.update_of_ne off ..
  | cons q qs =>
    have test : (Comparison.equal 161 5).target s=some false := by simp [Comparison.target,top,nil_,sampleHead,name]
    obtain ⟨u,rd,h₁,next,⟨k,third,other⟩,fixed⟩ := peek_exec s chain top nil_
    obtain ⟨v,x,y,z,reads,h₂,ha,hb,hc,typed,frozen⟩ := read_operands u (h₁ ▸ source) (h₁ ▸ chain.1) other
      ((fixed _ (by decide) (by decide)).trans current) ((fixed _ (by decide) (by decide)).trans top) third
    obtain ⟨t,choose,h₃,act,held⟩ := classify_exec v x y z p q.2 qs ha hb hc typed ((frozen 162 (.inr (by decide))).trans next)
      ((frozen 5 (.inl (by decide))).trans ((fixed 5 (by decide) (by decide)).trans nil_))
      ((frozen 19 (.inl (by decide))).trans ((fixed 19 (by decide) (by decide)).trans zero))
    refine ⟨t,by simp only [decision,Script.exec,test,Bool.false_eq_true,↓reduceIte,Option.bind_some,rd,reads,choose],
      h₃.trans (h₂.trans h₁),act,?_,?_⟩
    · rintro _ _ eq
      cases eq
      exact (held _ (by decide) (by decide)).trans ((frozen _ (.inr (by decide))).trans next)
    · intro j safe
      have low : j.val<163 := by rcases safe with h|rfl|rfl <;> first | decide | omega
      have ge : j.val<150 ∨ 159 ≤ j.val := by rcases safe with h|rfl|rfl <;> first | exact .inl h | exact .inr (by decide)
      have off (v : Fin 192) (lo : 150 ≤ v.val) (a : v≠160) (b : v≠161) : j≠v := by
        intro eq;subst j;rcases safe with h|h|h <;> first | omega | contradiction
      exact (held j low (off _ (by decide) (by decide) (by decide))).trans ((frozen j ge).trans
        (fixed j (off _ (by decide) (by decide) (by decide)) (off _ (by decide) (by decide) (by decide))))

end DCH.Merger.Physical.PaperReplace.ClippedLookup.HullScan
