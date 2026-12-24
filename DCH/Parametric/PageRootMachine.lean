module

public import DCH.Parametric.PageResidentMachine
import Mathlib.Tactic

/-! Publish one or two repaired resident pages. An overflowing root
gets a new two-child routing directory built from the published resident
extents and a new stable header. -/

@[expose] public section
noncomputable section
namespace DCH.IntervalTree.Sentinels.Symbolic.RecordKeys.PageRootMachine
open PointerMachine BTree BTree.Addressed.DirectoryMachine Merger.Physical.BridgeCode
open PageEditMachine (Kept Ref)
open PageResidentMachine (Header Resident Effect item)
open PageOverflowMachine (Packed)
open FingerTree.ReadCode.Block (Heap)
open scoped Classical

abbrev Mem := PointerMachine.Store 32 4
abbrev Code := Script 32 4

/-- The candidate sibling, grandparent, and old root use ports 21, 25,
and 20. The pair case saves both descriptor links before publishing. -/
def savePair : Code := ops [.assignment (.copy 1 22),.assignment (.copy 20 23)]
def useRight : Code := ops [.assignment (.copy 22 0),.assignment (.copy 21 20)]
def pair : Routine 32 4 := .seq 0 (savePair.code 0) (.seq 0 PageResidentMachine.program
  (.seq 0 (useRight.code 0) PageResidentMachine.program))
def childArgs : Code := ops [.read 23 3 0,.read 21 3 1,.assignment (.copy 25 20)]
def overflow : Routine 32 4 := .seq 0 pair (.seq 0 (childArgs.code 0)
  (.seq 0 (PageEditMachine.link.bank 16) PageResidentMachine.program))
def mark : Code := assign (.clear 5)
def program : Routine 32 4 := .seq 0 (mark.code 0) (.branch (.equal 1 5) PageResidentMachine.program overflow)

def parentPage {α : Type} (old sibling : ℕ) (a b : RecordKeys.Store α) :=
  RecordKeys.Page.link (.tip (item old a.dir)) (.tip (item sibling b.dir))

def Published {α : Type} (child : α→ℕ) (h : Heap 4) (old sibling grand : ℕ) : Growth (RecordKeys.Store α) → Prop
  | .one a => PageResidentMachine.Resident child id h old a.dir
  | .two a b => PageResidentMachine.Resident child id h old a.dir ∧ PageResidentMachine.Resident child id h sibling b.dir ∧
      PageResidentMachine.Resident id id h grand (parentPage old sibling a b)

def rootId {α : Type} (old grand : ℕ) : Growth (RecordKeys.Store α) → ℕ
  | .one _ => old
  | .two .. => grand

structure Slot (h : Heap 4) (i : ℕ) : Prop where
  header : ∃ r,h.lookup i=some r ∧ Header r

theorem Slot.after {h k : Heap 4} {i a} (slot : Slot h i) (step : Effect h k a) (ne : i≠a) :
    Slot k i := by obtain ⟨r,hit,ok⟩ := slot.header;exact ⟨r,step.frame _ ne _ hit,ok⟩

theorem Slot.mono {h k : Heap 4} {i} (slot : Slot h i) (keep : Kept h k) : Slot k i := by
  obtain ⟨r,hit,ok⟩ := slot.header;exact ⟨r,keep _ _ hit,ok⟩

theorem pair_runs {α β : Type} (child : α→ℕ) (parent : β→ℕ) (s : Mem) (old sib : β) (a b : RecordKeys.Store α)
    {i j} (left : Ref child s.heap a.dir i) (right : Ref child s.heap b.dir j)
    (lp : s.reg 0=.ptr i) (rp : s.reg 1=.ptr j)
    (ol : Slot s.heap (parent old)) (si : Slot s.heap (parent sib)) (distinct : parent old≠parent sib)
    (dest : s.reg 20=.ptr (parent old)) (other : s.reg 21=.ptr (parent sib)) :
    ∃ u,pair.Runs s u 100 (s.size+4) ∧ PageResidentMachine.Resident child parent u.heap old a.dir ∧ PageResidentMachine.Resident child parent u.heap sib b.dir ∧
      u.reg 23=.ptr (parent old) ∧ u.reg 21=.ptr (parent sib) ∧ u.reg 25=s.reg 25 ∧ u.size=s.size+4 ∧
      (∃ mid,Effect s.heap mid (parent old) ∧ Effect mid u.heap (parent sib)) := by
  let t := (s.put 22 (.ptr j)).put 23 (.ptr (parent old))
  have prep : savePair.exec s=some t := by simp [savePair,ops,Script.exec,Atom.exec,Assignment.eval,t,rp,dest,Store.put,Function.update]
  obtain ⟨hdr,rd,typed⟩ := ol.header
  obtain ⟨m,one,_,first,eff,sz,pass⟩ := PageResidentMachine.publish_runs child parent t old a.dir left lp rd typed dest
  let z := (m.put 0 (.ptr j)).put 20 (.ptr (parent sib))
  have next : useRight.exec m=some z := by
    simp [useRight,ops,Script.exec,Atom.exec,Assignment.eval,z,show m.reg 22=.ptr j from pass 22 (by decide),
      show m.reg 21=.ptr (parent sib) from (pass 21 (by decide)).trans other,Store.put,Function.update]
  obtain ⟨rhs,rr,rtype⟩ := (si.after eff distinct.symm).header
  obtain ⟨u,two,_,second,eff',sz',last_⟩ := PageResidentMachine.publish_runs child parent z sib b.dir (eff.refs right) rfl rr rtype rfl
  have tr := Routine.seq_runs 0 (savePair.sound 0 prep).1 (Routine.seq_runs 0 one (Routine.seq_runs 0 (useRight.sound 0 next).1 two))
  have ms : m.size=s.size+2 := sz
  have us : u.size=m.size+2 := sz'
  exact ⟨u,tr.mono (by decide) (by change max s.size (max (s.size+2) (max m.size (m.size+2)))≤_;omega),
    eff'.resident distinct first,second,(last_ 23 (by decide)).trans (pass 23 (by decide)),
    (last_ 21 (by decide)).trans ((pass 21 (by decide)).trans other),(last_ 25 (by decide)).trans (pass 25 (by decide)),
    by omega,⟨_,eff,eff'⟩⟩

private theorem via_keep {α β : Type} {child : α→ℕ} {parent : β→ℕ} {h k node p}
    (rep : PageResidentMachine.Resident child parent h node p) (keep : Kept h k) : PageResidentMachine.Resident child parent k node p := by
  obtain ⟨hdr,q,d,rd,field,qr,dr,tree,ref⟩ := rep.read
  exact ⟨_,_,_,keep _ _ rd,field,qr,dr,tree.mono keep,ref.mono keep⟩

private theorem overflow_runs {α : Type} (child : α→ℕ) (s : Mem) (old sib grand : ℕ) (a b : RecordKeys.Store α)
    {i j} (left : Ref child s.heap a.dir i) (right : Ref child s.heap b.dir j)
    (lp : s.reg 0=.ptr i) (rp : s.reg 1=.ptr j) (ol : Slot s.heap old) (si : Slot s.heap sib) (gr : Slot s.heap grand)
    (apart : old≠sib ∧ grand≠old ∧ grand≠sib) (dest : s.reg 20=.ptr old) (other : s.reg 21=.ptr sib)
    (parent : s.reg 25=.ptr grand) :
    ∃ u,overflow.Runs s u 244 (s.size+8) ∧ u.reg 0=.ptr grand ∧ Published child u.heap old sib grand (.two a b) ∧
      u.size=s.size+8 := by
  obtain ⟨m,kids,pa,pb,va,vb,vg,sz,_,effA,effB⟩ := pair_runs child id s old sib a b left right lp rp ol si apart.1 dest other
  obtain ⟨ha,qa,da,readA,_,_,linkA,_,refA⟩ := pa.read
  obtain ⟨hb,qb,db,readB,_,_,linkB,_,refB⟩ := pb.read
  let t := ((m.put 0 (.ptr da)).put 1 (.ptr db)).put 20 (.ptr grand)
  have ed : childArgs.exec m=some t := by
    simp [childArgs,ops,Script.exec,Atom.exec,Assignment.eval,Store.put,Function.update,t,va,vb,
      show m.heap.lookup old=_ from readA,show m.heap.lookup sib=_ from readB,linkA,linkB,vg.trans parent]
  obtain ⟨v,k,join_,root,pr,keep,vs⟩ := PageEditMachine.link_runs id (t.base (K:=16)) _ _ refA refB rfl rfl
  let z := v.extend (t.extra (K:=16) (R:=16))
  have joinRun := PageEditMachine.link.bank_runs (t.extra (K:=16) (R:=16)) join_
  rw [Store.extend_base] at joinRun
  obtain ⟨hdr,read,typed⟩ := (((gr.after effA apart.2.1).after effB apart.2.2).mono keep).header
  obtain ⟨u,done_,final,res,eff,us,_⟩ := PageResidentMachine.publish_runs id id z grand (parentPage old sib a b) pr root read typed rfl
  have tr := Routine.seq_runs 0 kids (Routine.seq_runs 0 (childArgs.sound 0 ed).1 (Routine.seq_runs 0 joinRun done_))
  have zs : z.size=m.size+2 := vs
  have fs : u.size=z.size+2 := us
  exact ⟨u,tr.mono (by decide) (by change max (s.size+4) (max m.size (max (m.size+2) (z.size+2)))≤_;omega),
    final,⟨eff.resident apart.2.1.symm (via_keep pa keep),eff.resident apart.2.2.symm (via_keep pb keep),res⟩,by omega⟩

/-- If the repaired page fits, the existing resident remains the root.
For an overflow, publish both siblings, link their freshly updated
extent descriptors, and publish the new level. Port 0 is the live root. -/
theorem root_runs {α : Type} (addr : α→ℕ) (s : Mem) (old sibling grand : ℕ) (g : Growth (RecordKeys.Store α))
    (pages : Packed addr (s.base (K:=2)) g) (oldSlot : Slot s.heap old) (siblingSlot : Slot s.heap sibling)
    (parentSlot : Slot s.heap grand) (apart : old≠sibling ∧ grand≠old ∧ grand≠sibling)
    (dest : s.reg 20=.ptr old) (other : s.reg 21=.ptr sibling) (parent : s.reg 25=.ptr grand) :
    ∃ u,program.Runs s u 248 (s.size+8) ∧ u.reg 0=.ptr (rootId old grand g) ∧ Published addr u.heap old sibling grand g ∧
      u.size=s.size+(match g with | .one _ => 2 | .two .. => 8) := by
  let t := s.put 5 .nil
  have init : mark.exec s=some t := rfl
  have zero : t.reg 5=.nil := rfl
  cases g with
  | one a =>
    obtain ⟨i,root,nil_,ref⟩ := pages
    have yes : (Comparison.equal 1 5).target t=some true := by simp [Comparison.target,show t.reg 1=.nil from nil_,zero]
    obtain ⟨hdr,read,h⟩ := oldSlot.header
    obtain ⟨u,run,atRoot,res,_,sz,_⟩ := PageResidentMachine.publish_runs addr id t old a.dir ref root read h dest
    have tr := Routine.seq_runs 0 (mark.sound 0 init).1 (Routine.branch_runs (Q:=overflow) yes run)
    exact ⟨u,tr.mono (by decide) (by change max s.size (max s.size (s.size+2))≤_;omega),atRoot,res,sz⟩
  | two a b =>
    obtain ⟨i,j,l,r,rl,rr⟩ := pages
    have no : (Comparison.equal 1 5).target t=some false := by simp [Comparison.target,show t.reg 1=.ptr j from r,zero]
    obtain ⟨u,run,atRoot,res,sz⟩ := overflow_runs addr t old sibling grand a b rl rr l r oldSlot siblingSlot parentSlot apart dest other parent
    have tr := Routine.seq_runs 0 (mark.sound 0 init).1 (Routine.branch_runs (P:=PageResidentMachine.program) no run)
    exact ⟨u,tr.mono (by decide) (by change max s.size (max s.size (s.size+8))≤_;omega),atRoot,res,sz⟩

def slotFields : Fin 4 → Fin 16 := ![9,7,8,9]
def reserveArgs : Code := ops [.assignment (.clear 9),.assignment (.copy 30 7),.assignment (.copy 31 8)]
def saveSibling : Code := assign (.copy 11 21)
def saveParent : Code := assign (.copy 11 25)
def reserve : Routine 32 4 := .seq 0 (reserveArgs.code 0) (.seq 0 ((MakeRecord.make 11 slotFields).bank 16)
  (.seq 0 (saveSibling.code 0) (.seq 0 ((MakeRecord.make 11 slotFields).bank 16) (saveParent.code 0))))
def grow : Routine 32 4 := .seq 0 (mark.code 0) (.branch (.equal 1 5) PageResidentMachine.program (.seq 0 reserve overflow))

theorem reserve_runs (s : Mem) {vertical contact} (vp : s.reg 30=.ptr vertical) (cp : s.reg 31=.ptr contact) :
    ∃ u a b,reserve.Runs s u 38 (s.size+2) ∧ u.reg 21=.ptr a ∧ u.reg 25=.ptr b ∧ Slot u.heap a ∧ Slot u.heap b ∧
      (∀ i∈s.heap.keys,i≠a ∧ i≠b) ∧ a≠b ∧ Kept s.heap u.heap ∧ u.size=s.size+2 ∧
      u.reg 0=s.reg 0 ∧ u.reg 1=s.reg 1 ∧ u.reg 20=s.reg 20 := by
  let t := ((s.put 9 .nil).put 7 (.ptr vertical)).put 8 (.ptr contact)
  have prep : reserveArgs.exec s=some t := by simp [reserveArgs,ops,Script.exec,Atom.exec,Assignment.eval,Store.put,Function.update,t,vp,cp]
  let first := MakeRecord.made (t.base (K:=16)) 11 slotFields
  let a := QueryPageMachine.fresh s.heap
  let m := first.extend (t.extra (K:=16) (R:=16))
  let mid := m.put 21 (.ptr a)
  let second := MakeRecord.made (mid.base (K:=16)) 11 slotFields
  let b := QueryPageMachine.fresh m.heap
  let v := second.extend (mid.extra (K:=16) (R:=16))
  let u := v.put 25 (.ptr b)
  let hdr := row .nil (.ptr vertical) (.ptr contact) .nil
  have typed : Header hdr := by
    refine ⟨⟨?_,⟨_,rfl⟩⟩,?_⟩
    · intro x;change Word.nil ≠ Word.scalar x;simp
    · intro l r i e;have bad := congrFun e 0;cases bad
  have h₁ : m.heap=s.heap.insert a hdr := by
    apply congrArg (s.heap.insert a);funext j;fin_cases j <;> rfl
  have h₂ : u.heap=m.heap.insert b hdr := by
    apply congrArg (m.heap.insert b);funext j;fin_cases j <;> rfl
  have f₁ : a∉s.heap.keys := fun h => Nat.not_succ_le_self _ (Finset.le_sup (f:=Nat.succ) h)
  have f₂ : b∉m.heap.keys := fun h => Nat.not_succ_le_self _ (Finset.le_sup (f:=Nat.succ) h)
  have k₁ : Kept s.heap m.heap := h₁ ▸ (QueryPageMachine.insert_fresh ..).1
  have k₂ : Kept m.heap u.heap := h₂ ▸ (QueryPageMachine.insert_fresh ..).1
  have aRow : m.heap.lookup a=some hdr := h₁ ▸ Finmap.lookup_insert _
  have apart : a≠b := fun e => f₂ (e ▸ Finmap.mem_of_lookup_eq_some aRow)
  have one := (MakeRecord.make 11 slotFields).bank_runs (t.extra (K:=16) (R:=16))
    (MakeRecord.make_runs (t.base (K:=16)) 11 slotFields (by decide))
  have two := (MakeRecord.make 11 slotFields).bank_runs (mid.extra (K:=16) (R:=16))
    (MakeRecord.make_runs (mid.base (K:=16)) 11 slotFields (by decide))
  rw [Store.extend_base] at one two
  have saved : saveSibling.exec m=some mid := rfl
  have top : saveParent.exec v=some u := rfl
  have tr := Routine.seq_runs 0 (reserveArgs.sound 0 prep).1 (Routine.seq_runs 0 one
    (Routine.seq_runs 0 (saveSibling.sound 0 saved).1 (Routine.seq_runs 0 two (saveParent.sound 0 top).1)))
  have ms : m.size=s.size+1 := (QueryPageMachine.insert_fresh s.heap ((t.base (K:=16)).reg ∘ slotFields)).2
  have vs : v.size=m.size+1 := (QueryPageMachine.insert_fresh m.heap ((mid.base (K:=16)).reg ∘ slotFields)).2
  refine ⟨u,a,b,tr.mono (by decide) (by change max s.size (max (s.size+1) (max m.size (max (m.size+1) v.size)))≤_;omega),
    rfl,rfl,⟨hdr,k₂ _ _ aRow,typed⟩,⟨hdr,h₂ ▸ Finmap.lookup_insert _,typed⟩,?_,apart,
    fun i w old => k₂ _ _ (k₁ i w old),by change v.size=_;omega,rfl,rfl,rfl⟩
  intro i hi
  refine ⟨fun e => f₁ (e ▸ hi),fun e => f₂ (e ▸ ?_)⟩
  rw [h₁];simp [Finmap.mem_keys,Finmap.mem_keys.mp hi]

def growthRows {α : Type} : Growth (RecordKeys.Store α) → ℕ
  | .one _ => 2
  | .two .. => 10

theorem growthRows_le {α : Type} (g : Growth (RecordKeys.Store α)) : growthRows g≤10 := by cases g <;> simp [growthRows]

/-- The executable root publisher allocates both new resident slots only
on overflow. Their physical addresses come from the allocator. -/
theorem grow_runs {α : Type} (addr : α→ℕ) (s : Mem) (old : ℕ) (g : Growth (RecordKeys.Store α))
    (pages : Packed addr (s.base (K:=2)) g) (oldSlot : Slot s.heap old) (dest : s.reg 20=.ptr old)
    {vertical contact} (vp : s.reg 30=.ptr vertical) (cp : s.reg 31=.ptr contact) :
    ∃ u sibling grand,grow.Runs s u 288 (s.size+10) ∧ u.reg 0=.ptr (rootId old grand g) ∧
      Published addr u.heap old sibling grand g ∧
      u.size=s.size+growthRows g ∧
      (∀ a b,g=.two a b → sibling∉s.heap.keys ∧ grand∉s.heap.keys ∧ sibling≠grand) := by
  let t := s.put 5 .nil
  have mk : mark.exec s=some t := rfl
  have zero : t.reg 5=.nil := rfl
  cases g with
  | one a =>
    obtain ⟨i,root,nil_,ref⟩ := pages
    have yes : (Comparison.equal 1 5).target t=some true := by simp [Comparison.target,show t.reg 1=.nil from nil_,zero]
    obtain ⟨hdr,read,h⟩ := oldSlot.header
    obtain ⟨u,run,atRoot,res,_,sz,_⟩ := PageResidentMachine.publish_runs addr id t old a.dir ref root read h dest
    have tr := Routine.seq_runs 0 (mark.sound 0 mk).1 (Routine.branch_runs (Q:=Routine.seq 0 reserve overflow) yes run)
    exact ⟨u,old,old,tr.mono (by decide) (by change max s.size (max s.size (s.size+2))≤_;omega),atRoot,res,sz,by simp⟩
  | two a b =>
    obtain ⟨i,j,l,r,rl,rr⟩ := pages
    have no : (Comparison.equal 1 5).target t=some false := by simp [Comparison.target,show t.reg 1=.ptr j from r,zero]
    obtain ⟨v,x,y,fresh_,px,py,sx,sy,free,apart,keep,vs,lp,rp,d⟩ := reserve_runs t vp cp
    obtain ⟨hdr,hit,_⟩ := oldSlot.header
    have ne := free old (Finmap.mem_of_lookup_eq_some hit)
    obtain ⟨u,run,atRoot,res,sz⟩ := overflow_runs addr v old x y a b (rl.mono keep) (rr.mono keep)
      (lp.trans l) (rp.trans r) (oldSlot.mono keep) sx sy ⟨ne.1,ne.2.symm,apart.symm⟩ (d.trans dest) px py
    have tr := Routine.seq_runs 0 (mark.sound 0 mk).1 (Routine.branch_runs (P:=PageResidentMachine.program) no (Routine.seq_runs 0 fresh_ run))
    have vsize : v.size=s.size+2 := vs
    refine ⟨u,x,y,tr.mono (by decide) (by change max s.size (max s.size (max (s.size+2) (v.size+8)))≤_;omega),
      atRoot,res,by change u.size=s.size+10;omega,fun _ _ _ => ⟨fun h => (free _ h).1 rfl,fun h => (free _ h).2 rfl,apart⟩⟩

end DCH.IntervalTree.Sentinels.Symbolic.RecordKeys.PageRootMachine
