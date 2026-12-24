module

public import DCH.Merger.Machine.ClippedOwnerLookup
public import DCH.Merger.Machine.HandleFields
import Mathlib.Tactic

/-! Evaluate the three old owner candidates at a replacement vertex and
write its new marked record. Homogeneous coefficients from the two defining
source vertices suffice for the strictly below test. Processing candidates in reverse preserves the first
successful match used by Apply Shortcuts. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace.ClippedLookup
open PointerMachine FingerTree.Code BridgeCode SourceSplice Overlay SpliceView SharedHandle
open scoped Classical

def slope (k : Shortcut) := k.right.2-k.left.2
def denominator (k : Shortcut) := k.right.1-k.left.1
def intercept (k : Shortcut) := k.left.2*denominator k-slope k*k.left.1

theorem denominator_pos (k : Shortcut) : 0<denominator k := sub_pos.mpr k.ordered

theorem height_product (k : Shortcut) (x : ℝ) :
    k.height x*denominator k=slope k*x+intercept k := by
  have hn : k.right.1-k.left.1≠0 := (denominator_pos k).ne'
  unfold Shortcut.height edgeSlope slope intercept denominator
  unfold slope
  field_simp [hn]
  ring

structure Equation (h : Storage) (addr : Shortcut→ℕ) (k : Shortcut) : Prop where
  slope : read h (addr k) 0=some (.scalar (slope k))
  intercept : read h (addr k) 4=some (.scalar (intercept k))
  denom : read h (addr k) 5=some (.scalar (denominator k))

def consider (reg : Reg) : Code :=
  .branch (.equal reg 5) .skip <| .seq (load reg 0 166) <| .seq (load reg 4 167) <|
  .seq (assign (.arithmetic .mul 166 164 166)) <| .seq (assign (.arithmetic .add 166 167 166)) <|
  .seq (load reg 5 167) <| .seq (assign (.arithmetic .mul 165 167 167)) <|
  .branch (.less 166 167) (assign (.copy reg 168)) .skip

def choice (a : Option Shortcut) (p : Point) (old : Option Shortcut) :=
  (a.filter (fun k => decide (k.height p.1<p.2))).or old

theorem consider_exec (s : Mem) {reg : Reg} (low : reg.val<164) (p : Point)
    (addr : Shortcut→ℕ) (opt was : Option Shortcut) (eqs : ∀k∈opt,Equation s.heap addr k)
    (base : s.reg reg=name (opt.map addr)) (prior : s.reg 168=name (was.map addr))
    (x : s.reg 164=.scalar p.1) (y : s.reg 165=.scalar p.2) (zero : s.reg 5=.nil) :
    ∃ t,(consider reg).exec s=some t ∧ t.heap=s.heap ∧
      t.reg 168=name ((choice opt p was).map addr) ∧
      ∀i : Reg,i∉([166,167,168] : List Reg) → t.reg i=s.reg i := by
  cases opt with
  | none =>
    exact ⟨s,by simp [consider,Script.exec,Comparison.target,base,zero,name],rfl,by simpa [choice] using prior,fun _ _ => rfl⟩
  | some k =>
    have ptr : s.reg reg=.ptr (addr k) := base
    obtain ⟨a,b,d⟩ := eqs k rfl
    let u := s.put 166 (.scalar (slope k))
    let v := u.put 167 (.scalar (intercept k))
    let w := v.put 166 (.scalar (slope k*p.1))
    let v₁ := w.put 166 (.scalar (k.height p.1*denominator k))
    let v₂ := v₁.put 167 (.scalar (denominator k))
    let z := v₂.put 167 (.scalar (p.2*denominator k))
    have separateReg (j : Fin 192) (h : (164 : ℕ) ≤ j.val) : reg ≠ j := fun eq => (low.trans_le h).ne (congrArg Fin.val eq)
    have ptrU : u.reg reg=.ptr (addr k) := by simpa [u,Store.put,separateReg 166 (by decide)] using ptr
    have ptrZ : z.reg reg=.ptr (addr k) := by simpa [z,v₂,v₁,w,v,u,Store.put,separateReg 166 (by decide),separateReg 167 (by decide)] using ptr
    have first : (load reg 0 166 : Code).exec s=some u := read_exec ptr a
    have second : (load reg 4 167 : Code).exec u=some v := read_exec ptrU b
    have mul_ : (assign (.arithmetic .mul 166 164 166) : Code).exec v=some w := by
      simp [v,u,w,assign,Script.exec,Atom.exec,Assignment.eval,Store.put,Function.update,x,Arithmetic.eval]
    have add_ : (assign (.arithmetic .add 166 167 166) : Code).exec w=some v₁ := by
      simp [v,u,w,v₁,assign,Script.exec,Atom.exec,Assignment.eval,Store.put,Function.update,Arithmetic.eval,height_product]
    have ptr₁ : v₁.reg reg=.ptr (addr k) := by simpa [v₁,w,v,u,Store.put,separateReg 166 (by decide),separateReg 167 (by decide)] using ptr
    have den_ : (load reg 5 167 : Code).exec v₁=some v₂ := read_exec ptr₁ d
    have scaled : (assign (.arithmetic .mul 165 167 167) : Code).exec v₂=some z := by
      simp [z,v₂,v₁,w,v,u,assign,Script.exec,Atom.exec,Assignment.eval,Store.put,Function.update,Arithmetic.eval,y]
    have initial : (Comparison.equal reg 5).target s=some false := by simp [Comparison.target,ptr,zero]
    have after : z.reg 168=s.reg 168 := by simp [z,v₂,v₁,w,v,u,Store.put,Function.update]
    have target : (Comparison.less 166 167).target z=some (decide (k.height p.1<p.2)) := by
      simp [Comparison.target,z,v₂,v₁,w,v,u,Store.put,Function.update,mul_lt_mul_iff_left₀ (denominator_pos k)]
    by_cases hit : k.height p.1<p.2
    · let t := z.put 168 (.ptr (addr k))
      have yes : (assign (.copy reg 168) : Code).exec z=some t := by simp [assign,Script.exec,Atom.exec,Assignment.eval,ptrZ,t]
      refine ⟨t,by simp only [consider,Script.exec,initial,Option.bind_some,Bool.false_eq_true,↓reduceIte,first,second,mul_,add_,den_,scaled,target,hit,decide_true,yes],rfl,
        by simp [t,Store.put,choice,Option.filter,hit,name],?_⟩
      intro i h;simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at h
      simp [t,z,v₂,v₁,w,v,u,Store.put,h.1,h.2.1,h.2.2]
    · refine ⟨z,by simp only [consider,Script.exec,initial,Option.bind_some,Bool.false_eq_true,↓reduceIte,first,second,mul_,add_,den_,scaled,target,hit,decide_false],rfl,
        by simpa [choice,Option.filter,hit] using after.trans prior,?_⟩
      intro i h;simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at h
      simp [z,v₂,v₁,w,v,u,Store.put,h.1,h.2.1]

def chooseOwner : Code := .seq (assign (.clear 168)) <| .seq (consider 162) <| .seq (consider 161) (consider 160)

theorem choose_exec (s : Mem) {v : SpliceView} (opts : AnchorOwners v) (p : Point) (addr : Shortcut→ℕ)
    (eqs : ∀k∈opts.candidates,Equation s.heap addr k)
    (l : s.reg 160=name (opts.left.map addr)) (m : s.reg 161=name (opts.center.map addr))
    (r : s.reg 162=name (opts.right.map addr)) (x : s.reg 164=.scalar p.1) (y : s.reg 165=.scalar p.2) (nul : s.reg 5=.nil) :
    ∃ t,chooseOwner.exec s=some t ∧ t.heap=s.heap ∧ t.reg 168=name ((opts.mark p).owner.map addr) ∧
      ∀i : Reg,i∉([166,167,168] : List Reg) → t.reg i=s.reg i := by
  let a := s.put 168 .nil
  have init : (assign (.clear 168) : Code).exec s=some a := rfl
  obtain ⟨b,ec₁,hb,w₁,fb⟩ := consider_exec a (reg:=162) (by decide) p addr opts.right none
    (fun k mem => eqs k (List.mem_append_right _ (Option.mem_toList.mpr mem))) r rfl x y nul
  obtain ⟨c,ec₂,hc,w₂,fc⟩ := consider_exec b (reg:=161) (by decide) p addr opts.center _
    (fun k mem => hb ▸ eqs k (List.mem_append_left _ (List.mem_append_right _ (Option.mem_toList.mpr mem))))
    ((fb 161 (by decide)).trans m) w₁ ((fb 164 (by decide)).trans x) ((fb 165 (by decide)).trans y) ((fb 5 (by decide)).trans nul)
  have saved (i : Reg) (m : i∉([166,167,168] : List Reg)) : c.reg i=a.reg i := (fc i m).trans (fb i m)
  obtain ⟨d,ec₃,hd,w₃,fd⟩ := consider_exec c (reg:=160) (by decide) p addr opts.left _
    (fun k mem => (hc.trans hb) ▸ eqs k (List.mem_append_left _ (List.mem_append_left _ (Option.mem_toList.mpr mem))))
    ((saved 160 (by decide)).trans l) w₂ ((saved 164 (by decide)).trans x) ((saved 165 (by decide)).trans y) ((saved 5 (by decide)).trans nul)
  have shape : (opts.mark p).owner=choice opts.left p (choice opts.center p (choice opts.right p none)) := by
    simp only [AnchorOwners.mark,AnchorOwners.candidates,List.find?_append,choice]
    cases opts.left <;> cases opts.center <;> cases opts.right <;> simp [Option.filter]
    all_goals split_ifs <;> simp_all
  refine ⟨d,by simp only [chooseOwner,Script.exec,init,Option.bind_some,ec₁,ec₂,ec₃],hd.trans (hc.trans hb),shape ▸ w₃,?_⟩
  intro i m
  have no : i≠168 := fun eq => m (by simp [eq])
  exact (fd i m).trans ((saved i m).trans (by simp [a,Store.put,no]))


/-- Write the column and strict owner to the addressed durable mark. -/
def paintMark : Code := .seq chooseOwner (.seq (putField 163 0 164) (putField 163 1 168))

def painted (h : Storage) (i : ℕ) (p : Point) (w : Word) := setField (setField h i 0 (.scalar p.1)) i 1 w

theorem paint_runs (s : Mem) {v : SpliceView} (opts : AnchorOwners v) (p : Point) (addr : Shortcut→ℕ)
    (eqs : ∀k∈opts.candidates,Equation s.heap addr k) (i : ℕ) (record : s.reg 163=.ptr i) (live : i∈s.heap.keys)
    (l : s.reg 160=name (opts.left.map addr)) (m : s.reg 161=name (opts.center.map addr))
    (r : s.reg 162=name (opts.right.map addr)) (x : s.reg 164=.scalar p.1) (y : s.reg 165=.scalar p.2) (nul : s.reg 5=.nil) :
    let mark := opts.mark p
    let w := name (mark.owner.map addr)
    ∃ t,(paintMark.code 5).Runs s t paintMark.cost s.size ∧ t.heap=painted s.heap i p w ∧
      read t.heap i 0=some (.scalar p.1) ∧ read t.heap i 1=some w ∧ t.heap.keys=s.heap.keys ∧
      (∀j f,j≠i ∨ f≠0 ∧ f≠1 → read t.heap j f=read s.heap j f) ∧
      ∀j : Reg,j∉([166,167,168] : List Reg) → t.reg j=s.reg j := by
  obtain ⟨a,chosen,heap,owner,frame⟩ := choose_exec s opts p addr eqs l m r x y nul
  let w := name ((opts.mark p).owner.map addr)
  let b : Mem := {a with heap:=setField a.heap i 0 (.scalar p.1)}
  let t : Mem := {b with heap:=setField b.heap i 1 w}
  have ptr : a.reg 163=.ptr i := (frame 163 (by decide)).trans record
  have data : a.reg 164=.scalar p.1 := (frame 164 (by decide)).trans x
  have src : i∈a.heap.keys := heap ▸ live
  have one : (putField 163 0 164 : Code).exec a=some b := by simpa only [b,data] using putField_exec (f:=0) (v:=164) ptr src
  have good : i∈b.heap.keys := by simpa only [b,set_keys] using src
  have two : (putField 163 1 168 : Code).exec b=some t := by
    have value : b.reg 168=w := owner
    simpa only [t,value] using putField_exec (s:=b) (b:=163) (f:=1) (v:=168) (show b.reg 163=.ptr i from ptr) good
  have run : paintMark.exec s=some t := by simp only [paintMark,Script.exec,chosen,Option.bind_some,one,two]
  refine ⟨t,(paintMark.sound 5 run).1,?_,?_,?_,?_,?_,frame⟩
  · simp only [t,b,painted,heap,w]
  · rw [show read t.heap i 0=read b.heap i 0 from read_set_other _ _ _ _ _ _ (.inr (by decide)),show read b.heap i 0=some (.scalar p.1) by simp [b,set_read src]]
  · simp [t,set_read good,w]
  · simp only [t,b,set_keys,heap]
  · intro j f safe
    calc read t.heap j f=read b.heap j f := read_set_other _ _ _ _ _ _ (safe.imp_right And.right)
         _=read a.heap j f := read_set_other _ _ _ _ _ _ (safe.imp_right And.left)
         _=read s.heap j f := by rw [heap]

end DCH.Merger.Physical.PaperReplace.ClippedLookup
