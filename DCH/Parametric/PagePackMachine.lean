module

public import DCH.Parametric.PageEditMachine
import Mathlib.Tactic

/-! Physical pairwise packing for the addressed page overflow algorithm.
Each output fork uses the same separator-writing program as a zipper
edit. Lists of page descriptors and their tails are bounded records. -/

@[expose] public section
noncomputable section
namespace DCH.IntervalTree.Sentinels.Symbolic.RecordKeys.PagePackMachine
open PointerMachine Merger.Physical.BridgeCode PageEditMachine
open BTree.Addressed.DirectoryMachine (row)
open FingerTree.ReadCode.Block (Heap)
open QueryPageMachine (fresh insert_fresh)
open scoped Classical

abbrev Mem := PointerMachine.Store (16+4) 4
abbrev Code := Script (16+4) 4
def listRow (i : ℕ) (t : Word) := row (.ptr i) t .nil .nil

inductive Forest {α : Type} (addr : α → ℕ) (h : Heap 4) : Word → List (RecordKeys.Page α) → Prop
  | nil : Forest addr h .nil []
  | cons {hd tail p i ps} (cell : h.lookup hd=some (listRow i tail))
      (page : Ref addr h p i) (more : Forest addr h tail ps) : Forest addr h (.ptr hd) (p::ps)

theorem Forest.mono {α} {addr : α → ℕ} {h k w ps} (f : Forest addr h w ps) (keep : Kept h k) :
    Forest addr k w ps := by
  induction f with
  | nil => exact .nil
  | cons lk p _ ih => exact .cons (keep _ _ lk) (p.mono keep) ih

def flag : Code := .branch (.equal 16 18) (set 19 1) (assign (.clear 19))
def flagWord (w : Word) : Word := if w=.nil then .scalar 1 else .nil
def Ready (s : Mem) (w a : Word) := s.reg 16=w ∧ s.reg 17=a ∧ s.reg 18=.nil ∧ s.reg 19=flagWord w

private theorem flag_exec (s : Mem) (z : s.reg 18=.nil) :
    flag.exec s=some (s.put 19 (flagWord (s.reg 16))) := by
  by_cases eq : s.reg 16=.nil <;> simp [flag,flagWord,Script.exec,Comparison.target,Merger.Physical.BridgeCode.set,
    assign,Atom.exec,Assignment.eval,z,eq]

def cellFields : Fin 4 → Fin 16 := ![0,3,15,15]
def beforeCell : Code := ops [.assignment (.copy 17 3),.assignment (.clear 15)]
def afterCell : Code := .seq (assign (.copy 2 17)) flag
def push : Routine (16+4) 4 := .seq 0 (beforeCell.code 0)
  (.seq 0 ((MakeRecord.make 2 cellFields).bank 4) (afterCell.code 0))

theorem push_runs {α : Type} (addr : α → ℕ) (s : Mem) {p i w a ps}
    (head : s.reg 0=.ptr i) (pRep : Ref addr s.heap p i) (ac : s.reg 17=a)
    (acc : Forest addr s.heap a ps) (cur : s.reg 16=w) (z : s.reg 18=.nil) :
    ∃ u b, push.Runs s u 25 (s.size+1) ∧ Ready u w b ∧ Forest addr u.heap b (p::ps) ∧
      Kept s.heap u.heap ∧ u.size=s.size+1 := by
  let v := (s.put 3 a).put 15 .nil
  have ev : beforeCell.exec s=some v := by simp [beforeCell,ops,Script.exec,Atom.exec,Assignment.eval,v,ac]
  let m := MakeRecord.made v.base 2 cellFields
  let d := fresh s.heap
  let b := m.extend v.extra
  have make := (MakeRecord.make 2 cellFields).bank_runs v.extra (MakeRecord.make_runs v.base 2 cellFields (by decide))
  rw [Store.extend_base] at make
  have data : v.base.reg ∘ cellFields=listRow i a := by
    funext j;fin_cases j <;> first | rfl | exact head
  have lk : b.heap.lookup d=some (listRow i a) := by
    change (s.heap.insert d (v.base.reg ∘ cellFields)).lookup d=_
    rw [data];exact Finmap.lookup_insert _
  have keep : Kept s.heap b.heap := (insert_fresh ..).1
  have sz : b.size=s.size+1 := (insert_fresh ..).2
  let t := b.put 17 (.ptr d)
  let u := t.put 19 (flagWord w)
  have act : flag.exec t=some u := by simpa only [show t.reg 16=w from cur] using flag_exec t z
  have set_ : afterCell.exec b=some u := by
    have cp : (assign (.copy 2 17) : Code).exec b=some t := rfl
    simp [afterCell,Script.exec,cp,act]
  have done_ := Routine.seq_runs 0 (beforeCell.sound 0 ev).1 (Routine.seq_runs 0 make (afterCell.sound 0 set_).1)
  exact ⟨u,.ptr d,done_.mono (by decide) (by change max s.size (max (s.size+1) b.size)≤_;rw [sz];omega),
    ⟨cur,rfl,z,rfl⟩,.cons lk (pRep.mono keep) (acc.mono keep),keep,sz⟩

def getPage (d : Fin 20) : Code := ops [.read 16 0 d,.read 16 1 16]
def joinPair : Routine (16+4) 4 := .seq 0 ((getPage 1).code 0) (.seq 0 (link.bank 4) push)
def step : Routine (16+4) 4 := .seq 0 ((getPage 0).code 0) (.branch (.equal 16 18) push joinPair)
def single : Routine (16+4) 4 := .seq 0 ((getPage 0).code 0) push

private def pulled (s : Mem) (d : Fin 20) (i : ℕ) (tail : Word) := (s.put d (.ptr i)).put 16 tail
private theorem get_exec (s : Mem) (d : Fin 20) (ne : d≠16) {hd i tail}
    (ptr : s.reg 16=.ptr hd) (lk : s.heap.lookup hd=some (listRow i tail)) :
    (getPage d).exec s=some (pulled s d i tail) := by
  simp [getPage,ops,Script.exec,Atom.exec,pulled,Store.put,Function.update_of_ne (Ne.symm ne),ptr,lk,listRow,row]

theorem single_run {α : Type} (addr : α → ℕ) (s : Mem) {p i hd tail ac ps}
    (lk : s.heap.lookup hd=some (listRow i tail)) (page : Ref addr s.heap p i)
    (acc : Forest addr s.heap ac ps) (ready : Ready s (.ptr hd) ac) :
    ∃ u b, single.Runs s u 30 (s.size+1) ∧ Ready u tail b ∧ Forest addr u.heap b (p::ps) ∧
      Kept s.heap u.heap ∧ u.size=s.size+1 := by
  let v := pulled s 0 i tail
  have ev := get_exec s 0 (by decide) ready.1 lk
  obtain ⟨u,b,run,ok,out,kept,sz⟩ := push_runs addr v rfl page ready.2.1 acc rfl ready.2.2.1
  have one := Routine.seq_runs 0 ((getPage 0).sound 0 ev).1 run
  exact ⟨u,b,one.mono (by decide) (by change max s.size (s.size+1)≤_;omega),ok,out,kept,sz⟩

private theorem step_one {α : Type} (addr : α → ℕ) (s : Mem) {p i hd ac ps}
    (lk : s.heap.lookup hd=some (listRow i .nil)) (page : Ref addr s.heap p i)
    (acc : Forest addr s.heap ac ps) (ready : Ready s (.ptr hd) ac) :
    ∃ u b, step.Runs s u 31 (s.size+1) ∧ Ready u .nil b ∧ Forest addr u.heap b (p::ps) ∧
      Kept s.heap u.heap ∧ u.size=s.size+1 := by
  let v := pulled s 0 i .nil
  have ev := get_exec s 0 (by decide) ready.1 lk
  obtain ⟨u,b,run,ok,out,kept,sz⟩ := push_runs addr v rfl page ready.2.1 acc rfl ready.2.2.1
  have end_ : (Comparison.equal 16 18).target v=some true := by simp [Comparison.target,
    show v.reg 16=.nil from rfl,show v.reg 18=.nil from ready.2.2.1]
  have one := Routine.seq_runs 0 ((getPage 0).sound 0 ev).1 (Routine.branch_runs (Q:=joinPair) end_ run)
  exact ⟨u,b,one.mono (by decide) (by change max s.size (max s.size (s.size+1))≤_;omega),ok,out,kept,sz⟩

private theorem step_two {α : Type} (addr : α → ℕ) (s : Mem) {p q i j hd nx tail ac ps}
    (lk : s.heap.lookup hd=some (listRow i (.ptr nx))) (page : Ref addr s.heap p i)
    (lk' : s.heap.lookup nx=some (listRow j tail)) (page' : Ref addr s.heap q j)
    (acc : Forest addr s.heap ac ps) (ready : Ready s (.ptr hd) ac) :
    ∃ u b, step.Runs s u 130 (s.size+3) ∧ Ready u tail b ∧ Forest addr u.heap b (RecordKeys.Page.link p q::ps) ∧
      Kept s.heap u.heap ∧ u.size=s.size+3 := by
  let v := pulled s 0 i (.ptr nx)
  let w := pulled v 1 j tail
  have first := get_exec s 0 (by decide) ready.1 lk
  have second := get_exec v 1 (by decide) (show v.reg 16=.ptr nx from rfl) lk'
  have test : (Comparison.equal 16 18).target v=some false := by simp [Comparison.target,
    show v.reg 16=.ptr nx from rfl,show v.reg 18=.nil from ready.2.2.1]
  obtain ⟨m,k,merged,mk,out,k₁,s₁⟩ := link_runs addr w.base p q page page' rfl rfl
  let y := m.extend w.extra
  have merge := link.bank_runs w.extra merged
  rw [Store.extend_base] at merge
  obtain ⟨u,b,run,ok,all_,k₂,s₂⟩ := push_runs addr y mk out ready.2.1 (acc.mono k₁) rfl ready.2.2.1
  have branch := Routine.branch_runs (P:=push) test
    (Routine.seq_runs 0 ((getPage 1).sound 0 second).1 (Routine.seq_runs 0 merge run))
  have one := Routine.seq_runs 0 ((getPage 0).sound 0 first).1 branch
  have sy : y.size=s.size+2 := s₁
  refine ⟨u,b,one.mono (by decide) ?_,ok,all_,fun a c h => k₂ a c (k₁ a c h),by omega⟩
  change max s.size (max s.size (max s.size (max (s.size+2) (y.size+1))))≤_
  rw [sy];omega

def pairLoop : Routine (16+4) 4 := .repeatWhile (.equal 19 18) 0 step
def reverseLoop : Routine (16+4) 4 := .repeatWhile (.equal 19 18) 0 single

private theorem stop {s : Mem} {a} (ok : Ready s .nil a) :
    (Comparison.equal 19 18).target s=some false := by simp [Comparison.target,ok.2.2.1,ok.2.2.2,flagWord]
private theorem go {s : Mem} {i a} (ok : Ready s (.ptr i) a) :
    (Comparison.equal 19 18).target s=some true := by simp [Comparison.target,ok.2.2.1,ok.2.2.2,flagWord]

theorem pair_loop {α : Type} (addr : α → ℕ) (s : Mem) {xs acc in_ ac}
    (stream : Forest addr s.heap in_ xs) (tail : Forest addr s.heap ac acc) (ok : Ready s in_ ac) :
    ∃ u b, pairLoop.Runs s u (132*xs.length+1) (s.size+3*xs.length) ∧ Ready u .nil b ∧
      Forest addr u.heap b ((RecordKeys.Page.pairs xs).ret.reverse++acc) ∧ Kept s.heap u.heap ∧
      u.size≤s.size+3*xs.length := by
  induction xs using RecordKeys.Page.pairs.induct generalizing s in_ ac acc with
  | case1 =>
    cases stream
    exact ⟨s,ac,(Routine.while_done (body:=step) (reg:=0) (stop ok)).mono (by simp) (by simp),
      ok,tail,fun _ _ h => h,by simp⟩
  | case2 p =>
    cases stream with | cons lk page rest =>
      cases rest
      obtain ⟨u,b,one,state,out,kept,sz⟩ := step_one addr s lk page tail ok
      have done_ : pairLoop.Runs u u 1 u.size := Routine.while_done (stop state)
      have walk := Routine.while_step (go ok) one done_
      exact ⟨u,b,walk.mono (by simp) (by simp [sz]),
        state,out,kept,by simp [sz]⟩
  | case3 p q xs ih =>
    cases stream with | cons lk page rest =>
      cases rest with | cons lk' page' more =>
        obtain ⟨v,b,one,ready,out,keep,sz⟩ := step_two addr s lk page lk' page' tail ok
        obtain ⟨u,a,loop_,end_,all_,ku,su⟩ := ih v (more.mono keep) out ready
        have walk := Routine.while_step (go ok) one loop_
        refine ⟨u,a,walk.mono ?_ ?_,end_,?_,fun i r hk => ku i r (keep i r hk),?_⟩
        · simp only [List.length_cons];omega
        · simp only [List.length_cons];omega
        · simpa [RecordKeys.Page.pairs,List.append_assoc] using all_
        · simp only [List.length_cons];omega


theorem reverse_loop {α : Type} (addr : α → ℕ) (s : Mem) {xs acc in_ ac}
    (stream : Forest addr s.heap in_ xs) (tail : Forest addr s.heap ac acc) (ok : Ready s in_ ac) :
    ∃ u b, reverseLoop.Runs s u (32*xs.length+1) (s.size+xs.length) ∧ Ready u .nil b ∧
      Forest addr u.heap b (xs.reverse++acc) ∧ Kept s.heap u.heap ∧ u.size=s.size+xs.length := by
  induction xs generalizing s in_ ac acc with
  | nil =>
    cases stream
    exact ⟨s,ac,(Routine.while_done (body:=single) (reg:=0) (stop ok)).mono (by simp) (by simp),ok,tail,
      fun _ _ h => h,by simp⟩
  | cons x xs ih =>
    cases stream with | cons lk page rest =>
      obtain ⟨v,b,one,ready,out,keep,sz⟩ := single_run addr s lk page tail ok
      obtain ⟨u,a,rec,done_,all_,ku,su⟩ := ih v (rest.mono keep) out ready
      have walk := Routine.while_step (go ok) one rec
      refine ⟨u,a,walk.mono ?_ ?_,done_,?_,fun i r hk => ku i r (keep i r hk),?_⟩
      · simp only [List.length_cons];omega
      · simp only [List.length_cons];omega
      · simpa [List.append_assoc] using all_
      · simp only [List.length_cons];omega

def reset : Code := .seq (ops [.assignment (.copy 17 16),.assignment (.clear 17),.assignment (.clear 18)]) flag
def pass : Routine (16+4) 4 := .seq 0 (reset.code 0) (.seq 0 pairLoop (.seq 0 (reset.code 0) reverseLoop))

private theorem reset_exec (s : Mem) (head : Word) (p : s.reg 17=head) :
    ∃ t,reset.exec s=some t ∧ t.heap=s.heap ∧ Ready t head .nil := by
  let v := ((s.put 16 head).put 17 .nil).put 18 .nil
  let t := v.put 19 (flagWord head)
  have init : (ops [.assignment (.copy 17 16),.assignment (.clear 17),.assignment (.clear 18)] : Code).exec s=some v := by
    simp [ops,Script.exec,Atom.exec,Assignment.eval,v,p]
  have end_ : flag.exec v=some t := flag_exec v rfl
  exact ⟨t,by simp [reset,Script.exec,init,end_],rfl,rfl,rfl,rfl,rfl⟩

private theorem pair_lengths {α : Type} (xs : List (RecordKeys.Page α)) :
    let k := (RecordKeys.Page.pairs xs).ret.length
    k≤xs.length ∧ xs.length+1≥2*k ∧ (xs≠[] → 0<k) := by
  induction xs using RecordKeys.Page.pairs.induct with
  | case1 => simp [RecordKeys.Page.pairs]
  | case2 => simp [RecordKeys.Page.pairs]
  | case3 p q xs ih =>
    simp only [RecordKeys.Page.pairs,List.length_cons]
    exact ⟨by omega,by omega,fun _ => Nat.succ_pos _⟩

theorem pass_runs {α : Type} (addr : α → ℕ) (s : Mem) {w xs}
    (head : s.reg 17=w) (stream : Forest addr s.heap w xs) :
    ∃ u b, pass.Runs s u (164*xs.length+25) (s.size+4*xs.length) ∧ u.reg 17=b ∧
      Forest addr u.heap b (RecordKeys.Page.pairs xs).ret ∧ Kept s.heap u.heap ∧
      u.size≤s.size+4*xs.length := by
  obtain ⟨a,i₁,h₁,ready⟩ := reset_exec s w head
  obtain ⟨b,v,pair,first,bs,kb,sb⟩ := pair_loop addr a (h₁ ▸ stream) .nil ready
  obtain ⟨m,i₂,h₂,rm⟩ := reset_exec b v first.2.1
  obtain ⟨u,t,rev,done_,out,ku,su⟩ := reverse_loop addr m (h₂ ▸ bs) .nil rm
  have run := Routine.seq_runs 0 (reset.sound 0 i₁).1 (Routine.seq_runs 0 pair
    (Routine.seq_runs 0 (reset.sound 0 i₂).1 rev))
  have sz₁ : a.size=s.size := congrArg (fun h => h.keys.card) h₁
  have sz₂ : m.size=b.size := congrArg (fun h => h.keys.card) h₂
  have le := (pair_lengths xs).1
  simp only [List.append_nil,List.length_reverse] at run su
  refine ⟨u,t,run.mono ?_ ?_,done_.2.1,by simpa using out,fun i row lk => ku i row (h₂ ▸ kb i row (h₁ ▸ lk)),by omega⟩
  · change 9+1+(132*xs.length+1+1+(9+1+(32*(RecordKeys.Page.pairs xs).ret.length+1)))≤_
    omega
  · omega

/-- Detect whether another pairing pass is needed by inspecting just the
first link. The empty input retains the caller's fallback descriptor. -/
def test : Code := .seq (assign (.clear 18)) (.branch (.equal 17 18) (set 19 1)
  (.seq (load 17 1 16) flag))
def packingBody : Routine (16+4) 4 := .seq 0 pass (test.code 0)
def packing : Routine (16+4) 4 := .repeatWhile (.equal 19 18) 0 packingBody
def finish : Code := .branch (.equal 17 18) (assign (.copy 14 0)) (load 17 0 0)

private theorem test_exec {α : Type} (addr : α → ℕ) (s : Mem) {w xs}
    (stream : Forest addr s.heap w xs) (head : s.reg 17=w) :
    ∃ u,test.exec s=some u ∧ u.heap=s.heap ∧ u.reg 17=w ∧ u.reg 18=.nil ∧ u.reg 14=s.reg 14 ∧
      u.reg 19=(if 2≤xs.length then .nil else .scalar 1) := by
  let a := s.put 18 .nil
  have nil_ : a.reg 18=.nil := rfl
  have ap : a.reg 17=w := head
  have cl : (assign (.clear 18) : Code).exec s=some a := rfl
  cases stream with
  | nil =>
    refine ⟨a.put 19 (.scalar 1),?_,rfl,head,rfl,rfl,rfl⟩
    simp only [test,Script.exec,cl,Option.bind_some]
    simp [Comparison.target,ap,nil_,Merger.Physical.BridgeCode.set,assign,Script.exec,Atom.exec,Assignment.eval]
  | @cons hd tail p i ps lk pg more =>
    let m := a.put 16 tail
    have ld : (load 17 1 16 : Code).exec a=some m := by
      simp [load,Script.exec,Atom.exec,ap,show a.heap.lookup hd=_ from lk,listRow,row,m]
    have ev : flag.exec m=some (m.put 19 (flagWord tail)) := flag_exec m nil_
    refine ⟨m.put 19 (flagWord tail),?_,rfl,head,rfl,rfl,?_⟩
    · simp [test,Script.exec,cl,Comparison.target,ap,nil_,ld,ev]
    · cases more <;> simp [m,Store.put,flagWord]

/-- Packing returns the address of the balanced page specified by the
functional pairing rounds. Running time and new rows are linear in the
number of supplied page roots. -/
def pack : Routine (16+4) 4 := .seq 0 (test.code 0) (.seq 0 packing (finish.code 0))

private theorem packing_runs {α : Type} (addr : α → ℕ) (s : Mem) (fallback : RecordKeys.Page α) {i w xs}
    (fallbackRep : Ref addr s.heap fallback i) (stream : Forest addr s.heap w xs) (head : s.reg 17=w)
    (nil_ : s.reg 18=.nil) (ready : s.reg 19=(if 2≤xs.length then .nil else .scalar 1))
    (fb : xs=[] → s.reg 14=.ptr i) :
    ∃ u n, packing.Runs s u (600*xs.length+1) (s.size+12*xs.length) ∧
      finish.exec u=some (u.put 0 (.ptr n)) ∧ Ref addr u.heap (RecordKeys.Page.collapse fallback xs).ret n ∧
      Kept s.heap u.heap ∧ u.size≤s.size+12*xs.length := by
  induction xs using RecordKeys.Page.collapse.induct fallback generalizing s i w with
  | case1 =>
    cases stream
    have stop_ : (Comparison.equal 19 18).target s=some false := by simp [Comparison.target,ready,nil_]
    have ev : finish.exec s=some (s.put 0 (.ptr i)) := by simp [finish,Script.exec,Comparison.target,head,nil_,assign,
      Atom.exec,Assignment.eval,fb rfl]
    exact ⟨s,i,(Routine.while_done (body:=packingBody) (reg:=0) stop_).mono (by simp) (by simp),ev,
      by simpa [RecordKeys.Page.collapse] using fallbackRep,fun _ _ h => h,by simp⟩
  | case2 p =>
    cases stream with | @cons hd tail _ j _ lk page more =>
      have stop_ : (Comparison.equal 19 18).target s=some false := by simp [Comparison.target,ready,nil_]
      have ev : finish.exec s=some (s.put 0 (.ptr j)) := by simp [finish,Script.exec,Comparison.target,head,nil_,load,Atom.exec,
        lk,listRow,row]
      exact ⟨s,j,(Routine.while_done (body:=packingBody) (reg:=0) stop_).mono (by simp) (by simp),ev,
        by simpa [RecordKeys.Page.collapse] using page,fun _ _ h => h,by simp⟩
  | case3 a b xs next ih =>
    let pages := a::b::xs
    let ps := (RecordKeys.Page.pairs pages).ret
    obtain ⟨z,v,one,top,forest,kz,sz⟩ := pass_runs addr s head stream
    obtain ⟨m,check,heap,cursor,clear_,_,state⟩ := test_exec addr z forest top
    have k : Kept s.heap m.heap := heap ▸ kz
    have mz : m.size=z.size := congrArg (fun h => h.keys.card) heap
    have ne : ps≠[] := by simp [ps,pages,RecordKeys.Page.pairs]
    obtain ⟨u,j,tail,out,pg,ku,su⟩ := ih m (fallbackRep.mono k) (heap ▸ forest) cursor clear_ state
      (fun empty => (ne empty).elim)
    have active : (Comparison.equal 19 18).target s=some true := by simp [Comparison.target,ready,nil_]
    have start := Routine.seq_runs 0 one (test.sound 0 check).1
    have run := Routine.while_step active start tail
    have shrink := (pair_lengths pages).2.1
    change pages.length+1≥2*ps.length at shrink
    have len : 2≤pages.length := by simp [pages]
    have sg : 3*ps.length ≤ 2*pages.length := by omega
    change z.size≤s.size+4*pages.length at sz
    change u.size≤m.size+12*ps.length at su
    refine ⟨u,j,run.mono ?_ ?_,out,?_,fun i r h => ku i r (k i r h),?_⟩
    · change (164*pages.length+25+1+7)+2+(600*ps.length+1)≤600*pages.length+1
      omega
    · change max (max s.size (max (s.size+4*pages.length) z.size)) (max m.size (m.size+12*ps.length))≤s.size+12*pages.length
      omega
    · simpa only [RecordKeys.Page.collapse] using pg
    · change u.size≤s.size+12*pages.length;omega

theorem pack_runs {α : Type} (addr : α → ℕ) (s : Mem) (fallback : RecordKeys.Page α) {i w xs}
    (fallbackRep : Ref addr s.heap fallback i) (stream : Forest addr s.heap w xs)
    (head : s.reg 17=w) (fb : xs=[] → s.reg 14=.ptr i) :
    ∃ u n, pack.Runs s u (600*xs.length+12) (s.size+12*xs.length) ∧
      u.reg 0=.ptr n ∧ Ref addr u.heap (RecordKeys.Page.collapse fallback xs).ret n ∧
      Kept s.heap u.heap ∧ u.size≤s.size+12*xs.length := by
  obtain ⟨v,init,vh,hd,cl,spare,ready⟩ := test_exec addr s stream head
  obtain ⟨u,n,loops,ev,pg,keep,sz⟩ := packing_runs addr v fallback (vh ▸ fallbackRep) (vh ▸ stream) hd cl ready
    (fun empty => spare.trans (fb empty))
  have run := Routine.seq_runs 0 (test.sound 0 init).1 (Routine.seq_runs 0 loops (finish.sound 0 ev).1)
  have same : v.size=s.size := congrArg (fun h => h.keys.card) vh
  exact ⟨u.put 0 (.ptr n),n,run.mono (by change 7+1+(600*xs.length+1+1+2)≤_;omega) (by omega),
    rfl,pg,fun i r lk => keep i r (vh ▸ lk),by change u.size≤_;omega⟩


theorem store_pack_runs {α : Type} (addr : α → ℕ) (s : Mem) (fallback : RecordKeys.Item α)
    (xs : List (RecordKeys.Item α)) (arity : ℕ) {i w}
    (fallbackRep : Ref addr s.heap (.tip fallback) i)
    (stream : Forest addr s.heap w (xs.map RecordKeys.Page.tip))
    (head : s.reg 17=w) (fb : xs=[] → s.reg 14=.ptr i) :
    ∃ u n, pack.Runs s u (600*xs.length+12) (s.size+12*xs.length) ∧
      u.reg 0=.ptr n ∧ Ref addr u.heap (RecordKeys.Store.pack fallback xs arity).ret.dir n ∧
      Kept s.heap u.heap ∧ u.size≤s.size+12*xs.length := by
  have eq (empty : xs.map RecordKeys.Page.tip=[]) := fb (List.map_eq_nil_iff.mp empty)
  simpa only [List.length_map,RecordKeys.Store.pack,RecordKeys.Page.build] using pack_runs addr s (.tip fallback) fallbackRep stream head eq

end DCH.IntervalTree.Sentinels.Symbolic.RecordKeys.PagePackMachine
