module

public import DCH.Merger.Machine.ClippedWingRoof
import Mathlib.Tactic

/-! Read the nearest retained vertex of either wing, and the newly
constructed local roof, to form the short array for the strict splice
scan. The unchanged exterior tails are never traversed. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace.ClippedLookup
open PointerMachine FingerTree.Code BridgeCode SourceSplice Overlay ApplyShortcuts
open scoped Classical

def cloneSample (src : Reg) : Routine R F :=
  .seq 5 ((HullScan.triple src 184 185 186).code 5) (pushSample 184 185 186)
def cloneCost := (HullScan.triple 146 184 185 186).cost+1+11

private theorem clone_sample (s : Mem) {ps base} (stack : SampleStack s ps base) (src : Reg) (low : src.val<184)
    {i p} (ptr : s.reg src=.ptr i) (pt : Sample s.heap i p) :
    ∃t,(cloneSample src).Runs s t cloneCost (s.size+1) ∧ t.size=s.size+1 ∧ Nonempty (SampleStack t (p::ps) base) ∧
      Grows s.heap t.heap ∧ ∀j : Reg,j.val<183 → j≠156 → t.reg j=s.reg j := by
  have outside {j : Reg} (bound : j.val<184) (i : Fin 192) (high : 184 ≤ i.val) : j≠i := fun e => (bound.trans_le high).ne (congrArg Fin.val e)
  obtain ⟨u,v,read_,heap,at_,x,y,d,keep⟩ := HullScan.triple_exec s pt src 184 185 186 ptr (outside low _ (by decide))
    (outside low _ (by decide)) (by decide) (by decide) (by decide)
  have same (j : Reg) (little : j.val<184) : u.reg j=s.reg j :=
    keep _ (outside little _ (by decide)) (outside little _ (by decide)) (outside little _ (by decide))
  have next : SampleStack u ps base := ⟨stack.rows,stack.values,(same _ (by decide)).trans stack.top,
    heap ▸ stack.stored,stack.distinct,heap ▸ stack.baseLive,stack.private_⟩
  obtain ⟨t,emit,size,out,grow,ports⟩ := push_sample u next v at_ 184 185 186 (by decide) (by decide) (by decide) x y d
  have sz : u.size=s.size := congrArg (fun h => h.keys.card) heap
  exact ⟨t,(Routine.seq_runs 5 ((HullScan.triple src 184 185 186).sound 5 read_).1 emit).mono (by rfl) (by omega),
    by omega,out,heap ▸ grow,fun j bound ne => (ports j ne (fun e => bound.ne (congrArg Fin.val e))).trans (same j (by omega))⟩

def cloneOptional (src : Reg) : Routine R F := .branch (.equal src 5) (.skip R F) (cloneSample src)

private theorem clone_optional (s : Mem) {ps base} (stack : SampleStack s ps base) (src : Reg) (low : src.val<184)
    (rows : List Point) (loc : Point→ℕ) (ptr : s.reg src=wingEnd loc rows) (pt : ∀p∈rows,Sample s.heap (loc p) p) (nil_ : s.reg 5=.nil) :
    ∃t,(cloneOptional src).Runs s t (cloneCost+1) (s.size+rows.head?.toList.length) ∧ t.size=s.size+rows.head?.toList.length ∧
      Nonempty (SampleStack t (rows.head?.toList++ps) base) ∧ Grows s.heap t.heap ∧ ∀j : Reg,j.val<183 → j≠156 → t.reg j=s.reg j := by
  cases rows with
  | nil =>
    have test : (Comparison.equal src 5).target s=some true := by simp [Comparison.target,ptr,nil_,wingEnd,name]
    exact ⟨s,(Routine.branch_runs (Q:=cloneSample src) test (Routine.skip_runs s)).mono (by omega) (by simp),
      by simp,⟨stack⟩,.refl _,fun _ _ _ => rfl⟩
  | cons p rest =>
    have real_ : s.reg src=.ptr (loc p) := ptr
    have test : (Comparison.equal src 5).target s=some false := by simp [Comparison.target,real_,nil_]
    obtain ⟨t,one,size,out,frame,keep⟩ := clone_sample s stack src low real_ (pt p List.mem_cons_self)
    exact ⟨t,(Routine.branch_runs (P:=Routine.skip R F) test one).mono le_rfl (by simp),size,out,frame,keep⟩

def cloneTest : Code := .branch (.equal 146 5) (set 143 0) (set 143 1)
def cloneNext : Code := .seq (load 146 6 146) cloneTest
def cloneStep : Routine R F := .seq 5 (cloneSample 146) (cloneNext.code 5)
def cloneLoop : Routine R F := .repeatWhile (.less 19 143) 5 cloneStep
def cloneUnit := cloneCost+1+cloneNext.cost+2

private theorem clone_flag (s : Mem) :
    cloneTest.exec s=some (s.put 143 (.scalar (if s.reg 146=s.reg 5 then 0 else 1))) := by
  by_cases h : s.reg 146=s.reg 5 <;> simp [cloneTest,Script.exec,Comparison.target,h,BridgeCode.set,assign,Atom.exec,Assignment.eval]

private theorem Grows.hull {h k rows} (g : Grows h k) (hull : HullScan.HullRows h rows) : HullScan.HullRows k rows := by
  induction rows with
  | nil => trivial
  | cons q qs ih => exact ⟨g.sample hull.1,g.read hull.2.1,ih hull.2.2⟩

private theorem clone_loop (s : Mem) {ps base} (stack : SampleStack s ps base) (rows : List HullScan.Row)
    (hull : HullScan.HullRows s.heap rows) (ptr : s.reg 146=sampleHead rows) (nil_ : s.reg 5=.nil) (zero : s.reg 19=.scalar 0)
    (flag : s.reg 143=.scalar (if s.reg 146=s.reg 5 then 0 else 1)) :
    ∃t,cloneLoop.Runs s t (cloneUnit*rows.length+1) (s.size+rows.length) ∧ t.size=s.size+rows.length ∧
      Nonempty (SampleStack t ((rows.map Prod.snd).reverse++ps) base) ∧ Grows s.heap t.heap ∧
      ∀j : Reg,j.val<183 → j∉[143,146,156] → t.reg j=s.reg j := by
  induction rows generalizing s ps with
  | nil =>
    have off : (Comparison.less 19 143).target s=some false := by norm_num [Comparison.target,zero,flag,ptr,nil_,sampleHead,name]
    exact ⟨s,by simpa [cloneLoop] using Routine.while_done (body:=cloneStep) (reg:=5) off,by simp,⟨stack⟩,.refl _,fun _ _ _ => rfl⟩
  | cons q qs ih =>
    have on : (Comparison.less 19 143).target s=some true := by norm_num [Comparison.target,zero,flag,ptr,nil_,sampleHead,name]
    obtain ⟨u,one,size,⟨head⟩,grows,keep⟩ := clone_sample s stack 146 (by decide) ptr hull.1
    let v := u.put 146 (sampleHead qs)
    let w := v.put 143 (.scalar (if v.reg 146=v.reg 5 then 0 else 1))
    have advance : (load 146 6 146 : Code).exec u=some v := read_exec ((keep _ (by decide) (by decide)).trans ptr) (grows.read hull.2.1)
    have ar : cloneNext.exec u=some w := by simp only [cloneNext,Script.exec,advance,Option.bind_some,clone_flag,w]
    have low (j : Reg) (h : j.val<183) (clear : j∉[143,146,156]) : w.reg j=s.reg j := by
      simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at clear
      exact (Function.update_of_ne clear.1 ..).trans ((Function.update_of_ne clear.2.1 ..).trans (keep _ h clear.2.2))
    have middle : SampleStack w (q.2::ps) base := ⟨head.rows,head.values,head.top,head.stored,head.distinct,head.baseLive,head.private_⟩
    obtain ⟨t,rest,sz,out,g,ports⟩ := ih w middle (grows.hull hull.2.2) rfl ((low _ (by decide) (by decide)).trans nil_)
      ((low _ (by decide) (by decide)).trans zero) rfl
    have body := Routine.seq_runs 5 one (cloneNext.sound 5 ar).1
    have run := Routine.while_step on body rest
    have ws : w.size=u.size := rfl
    refine ⟨t,run.mono ?_ (by simp only [List.length_cons];omega),by simp only [List.length_cons];omega,
      by simpa only [List.map_cons,List.reverse_cons,List.append_assoc,List.singleton_append] using out,grows.trans g,
      fun j h clear => (ports _ h clear).trans (low _ h clear)⟩
    simp only [cloneUnit,List.length_cons,Nat.mul_add,Nat.mul_one];omega

def startCopies : Code := .seq (assign (.copy 149 144)) <|
  .seq (assign (.copy 161 146)) <| .seq (assign (.clear 156)) cloneTest
def copyStitch : Routine R F := .seq 5 (startCopies.code 5) <| .seq 5 (cloneOptional 147) <| .seq 5 cloneLoop (cloneOptional 148)
def copyWork (n : ℕ) := startCopies.cost+1+(cloneCost+1)+1+(cloneUnit*n+1)+1+(cloneCost+1)

theorem copy_stitch (s : Mem) {base raw core l r} (loc : Point→ℕ) (bound : WingPorts s l r loc) (roof : LocalRoof s raw core base)
    (nil_ : s.reg 5=.nil) (zero : s.reg 19=.scalar 0) :
    let pts := l.head?.toList++core++r.head?.toList
    ∃t,copyStitch.Runs s t (copyWork core.length) (s.size+pts.length) ∧ t.size=s.size+pts.length ∧
      Nonempty (SampleStack t pts.reverse s.heap.keys) ∧ Grows s.heap t.heap ∧ t.reg 144=sampleHead roof.samples ∧
      ∀i : Reg,i.val<143 ∨ i=147 ∨ i=148 → t.reg i=s.reg i := by
  let v := ((s.put 144 (sampleHead roof.samples)).put 146 (sampleHead roof.extremes)).put 156 .nil
  let u := v.put 143 (.scalar (if v.reg 146=v.reg 5 then 0 else 1))
  have init : startCopies.exec s=some u := by
    let a := s.put 144 (sampleHead roof.samples)
    let b := a.put 146 (sampleHead roof.extremes)
    have e : (assign (.copy 149 144) : Code).exec s=some a := by change some (s.put 144 (s.reg 149))=_;rw [roof.inputPort]
    have f : (assign (.copy 161 146) : Code).exec a=some b := by change some (a.put 146 (s.reg 161))=_;rw [roof.outputPort]
    have c : (assign (.clear 156) : Code).exec b=some v := rfl
    simp only [startCopies,Script.exec,e,Option.bind_some,f,c,clone_flag,u]
  have blank : SampleStack u [] s.heap.keys := ⟨[],rfl,rfl,trivial,by simp,Finset.Subset.refl _,by simp⟩
  obtain ⟨a,first,szA,⟨before⟩,g₁,f₁⟩ := clone_optional u blank 147 (by decide) l loc bound.leftHead
    (fun p m => bound.coordinates p (List.mem_append_left _ m)) nil_
  have flag : a.reg 143=.scalar (if a.reg 146=a.reg 5 then 0 else 1) := by
    rw [f₁ _ (by decide) (by decide),f₁ 146 (by decide) (by decide),f₁ 5 (by decide) (by decide)]
    rfl
  obtain ⟨b,series,szB,⟨after_⟩,g₂,f₂⟩ := clone_loop a before roof.extremes (g₁.hull roof.outputList)
    ((f₁ 146 (by decide) (by decide)).trans rfl) ((f₁ _ (by decide) (by decide)).trans nil_)
    ((f₁ _ (by decide) (by decide)).trans zero) flag
  have g : Grows s.heap b.heap := g₁.trans g₂
  have kept (j : Reg) (h : j.val<183) (ne : j∉[143,146,156]) : b.reg j=u.reg j :=
    (f₂ _ h ne).trans (f₁ _ h (fun e => ne (by simp [e])))
  obtain ⟨t,last,szT,rows,g₃,f₃⟩ := clone_optional b after_ 148 (by decide) r loc ((kept _ (by decide) (by decide)).trans bound.rightHead)
    (fun p m => g.sample (bound.coordinates p (List.mem_append_right _ m))) ((kept _ (by decide) (by decide)).trans nil_)
  have all_ := Routine.seq_runs 5 (startCopies.sound 5 init).1 (Routine.seq_runs 5 first (Routine.seq_runs 5 series last))
  have sz : u.size=s.size := rfl
  have len : roof.extremes.length=core.length := by simpa only [List.length_map] using congrArg List.length roof.outputValue
  have opt (q : Option Point) : q.toList.reverse=q.toList := by cases q <;> rfl
  refine ⟨t,all_.mono (by simp only [copyWork,len];omega) (by simp only [List.length_append];omega),
    by simp only [List.length_append];omega,?_,g.trans g₃,
    (f₃ 144 (by decide) (by decide)).trans ((kept 144 (by decide) (by decide)).trans rfl),?_⟩
  · simpa only [roof.outputValue,List.append_nil,List.reverse_append,opt,List.append_assoc] using rows
  · intro j safe
    have low : j.val<183 := by rcases safe with h|rfl|rfl <;> first | decide | omega
    have off (i : Fin 192) (large : 143 ≤ i.val ∧ i≠147 ∧ i≠148) : j≠i := by
      intro eq;subst j;exact safe.elim (fun h => (Nat.not_lt_of_ge large.1) h) (fun h => h.elim large.2.1 large.2.2)
    have clear : j∉([143,146,156] : List Reg) := by simp only [List.mem_cons,List.not_mem_nil,or_false,not_or];exact ⟨off _ (by decide),off _ (by decide),off _ (by decide)⟩
    exact (f₃ _ (by omega) (off _ (by decide))).trans ((kept _ (by omega) clear).trans (by simp only [u,v,Store.put,
      Function.update_of_ne (off 143 (by decide)),Function.update_of_ne (off 144 (by decide)),Function.update_of_ne (off 146 (by decide)),Function.update_of_ne (off 156 (by decide))]))

end DCH.Merger.Physical.PaperReplace.ClippedLookup
