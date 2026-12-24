module

public import DCH.Parametric.QueryPageMachine
public import DCH.Merger.Machine.BridgeScript
import Mathlib.Tactic

/-! Destructive teardown of a whole superseded routing directory. Once
detached, a directory can use the denominator field of each pending
node as its work-list link. No stack or allocator is required. -/

@[expose] public section
noncomputable section
namespace DCH.IntervalTree.Sentinels.Symbolic.RecordKeys.DirectoryRetireMachine
open PointerMachine BTree BTree.Addressed.DirectoryMachine Merger.Physical.BridgeCode
open QueryPageMachine (materialize materialize_spec fresh insert_fresh)
open FingerTree.ReadCode.Block (Heap)
open FingerTree.Code.Flow
open scoped Classical

inductive Shape
  | tip (addr : ℕ)
  | fork (addr : ℕ) (left right : Shape)

def Shape.root : Shape → ℕ | .tip i | .fork i _ _ => i
def Shape.names : Shape → List ℕ
  | .tip i => [i]
  | .fork i l r => i::(l.names++r.names)

theorem Shape.root_mem (t : Shape) : t.root∈t.names := by cases t <;> simp [root,names]

/-- Teardown never needs a key numerator's value or a denominator.
The null numerator continues to distinguish terminal records. -/
def Shape.Valid (h : Heap 4) : Shape → Prop
  | .tip i => ∃ r,h.lookup i=some r ∧ r 0=.nil
  | .fork i l q => (∃ r,h.lookup i=some r ∧ r 0≠.nil ∧ r 2=.ptr l.root ∧ r 3=.ptr q.root) ∧
      l.Valid h ∧ q.Valid h

theorem Shape.Valid.get {h : Heap 4} {t : Shape} (v : t.Valid h) :
    ∃ r,h.lookup t.root=some r := by
  cases t with
  | tip => obtain ⟨r,lk,_⟩ := v;exact ⟨r,lk⟩
  | fork => obtain ⟨r,lk,_⟩ := v.1;exact ⟨r,lk⟩

private theorem Shape.Valid.transport {h k : Heap 4} {t : Shape} (ok : t.Valid h)
    (stable : ∀ i∈t.names,∀ r,h.lookup i=some r → ∃ v,k.lookup i=some v ∧ ∀ f≠1,v f=r f) : t.Valid k := by
  induction t with
  | tip i =>
    obtain ⟨r,lk,tag⟩ := ok
    obtain ⟨v,new_,same⟩ := stable i List.mem_cons_self r lk
    exact ⟨v,new_,(same 0 (by decide)).trans tag⟩
  | fork i l q il iq =>
    obtain ⟨⟨r,lk,tag,a,b⟩,left,right⟩ := ok
    obtain ⟨v,new_,same⟩ := stable i List.mem_cons_self r lk
    refine ⟨⟨v,new_,(same 0 (by decide)) ▸ tag,(same 2 (by decide)).trans a,(same 3 (by decide)).trans b⟩,
      il left (fun j m => stable j (List.mem_cons_of_mem _ (List.mem_append_left _ m))),
      iq right (fun j m => stable j (List.mem_cons_of_mem _ (List.mem_append_right _ m)))⟩

theorem Shape.Valid.mono {h k : Heap 4} {t : Shape} (ok : t.Valid h)
    (keep : ∀ i r,h.lookup i=some r → k.lookup i=some r) : t.Valid k :=
  ok.transport (fun i _ r lk => ⟨r,keep i r lk,fun _ _ => rfl⟩)

def thread (h : Heap 4) (i : ℕ) (r : Fin 4 → Word) (tail : Word) :=
  h.insert i (Function.update r 1 tail)

private theorem Shape.Valid.thread {h : Heap 4} {t : Shape} (v : t.Valid h) {i r} (lk : h.lookup i=some r)
    (tail : Word) : t.Valid (DirectoryRetireMachine.thread h i r tail) := by
  apply v.transport
  intro k _ q read
  by_cases eq : k=i
  · subst k;rw [lk] at read;obtain rfl := Option.some.inj read
    exact ⟨_,Finmap.lookup_insert _,fun _ ne => Function.update_of_ne ne ..⟩
  · exact ⟨_,(Finmap.lookup_insert_of_ne _ eq).trans read,fun _ _ => rfl⟩

private theorem Shape.Valid.erase {h : Heap 4} {t : Shape} (v : t.Valid h) {i} (absent : i∉t.names) :
    t.Valid (h.erase i) := v.transport (fun j hj r lk =>
  ⟨r,(Finmap.lookup_erase_ne (show j≠i from fun eq => absent (eq ▸ hj))).trans lk,fun _ _ => rfl⟩)

def front : List Shape → Word | [] => .nil | t::_ => .ptr t.root

def Threads (h : Heap 4) : List Shape → Prop
  | [] => True
  | t::ts => (∃ r,h.lookup t.root=some r ∧ r 1=front ts) ∧ Threads h ts

private theorem Threads.transport {h k : Heap 4} {ts : List Shape} (v : Threads h ts)
    (keep : ∀ t∈ts,∀ r,h.lookup t.root=some r → k.lookup t.root=some r) : Threads k ts := by
  induction ts with
  | nil => trivial
  | cons t ts ih =>
    obtain ⟨⟨r,lk,w⟩,tail⟩ := v
    exact ⟨⟨_,keep t List.mem_cons_self r lk,w⟩,ih tail (fun q m => keep q (List.mem_cons_of_mem _ m))⟩

abbrev Mem := PointerMachine.Store 8 4
abbrev Code := Script 8 4
def release : Routine 8 4 := ⟨2,0,fun i => if i=0 then .release 0 1 else .halt⟩
private theorem release_runs (s : Mem) {i} (ptr : s.reg 0=.ptr i) (live : i∈s.heap.keys) :
    release.Runs s {s with heap:=s.heap.erase i} 1 s.size := by
  have step : release.machine.step (release.state release.first s)=some (release.state (1 : Fin 2) {s with heap:=s.heap.erase i}) := by
    simp [release,Routine.machine,Routine.state,PointerMachine.step,ptr,Finmap.mem_keys.mp live]
  exact ⟨(1 : Fin 2),rfl,(Trace.step step (.refl _)).weaken le_rfl
    (by change max s.heap.keys.card (s.heap.erase i).keys.card≤_;rw [Finmap.keys_erase];simp [Store.size,Finset.card_erase_le])⟩

def readNode : Code := ops [.read 0 0 2,.read 0 1 3]
def stitch : Code := ops [.read 0 2 4,.read 0 3 5,.write 5 1 3,.write 4 1 5,.assignment (.copy 4 3)]
def flag : Code := .branch (.equal 0 1) (set 6 1) (assign (.clear 6))
def advance : Code := .seq (assign (.copy 3 0)) flag
def finishNode : Routine 8 4 := .seq 0 release (advance.code 0)
def body : Routine 8 4 := .seq 0 (readNode.code 0) (.seq 0 ((Script.branch (.equal 2 1) .skip stitch).code 0) finishNode)
def loop : Routine 8 4 := .repeatWhile (.equal 6 1) 0 body
def flagWord (w : Word) : Word := if w=.nil then .scalar 1 else .nil
def Ready (s : Mem) (xs : List Shape) := s.reg 0=front xs ∧ s.reg 1=.nil ∧ s.reg 6=flagWord (front xs)

private theorem flag_exec (s : Mem) (z : s.reg 1=.nil) :
    flag.exec s=some (s.put 6 (flagWord (s.reg 0))) := by
  by_cases eq : s.reg 0=.nil <;> simp [flag,Script.exec,Comparison.target,Merger.Physical.BridgeCode.set,
    assign,Atom.exec,Assignment.eval,z,eq,flagWord]

private theorem finish_runs (s : Mem) (ts : List Shape) {i} (ptr : s.reg 0=.ptr i)
    (live : i∈s.heap.keys) (after_ : s.reg 3=front ts) (nil_ : s.reg 1=.nil) :
    ∃ v, finishNode.Runs s v 6 s.size ∧ v.heap=s.heap.erase i ∧ Ready v ts := by
  let d : Mem := {s with heap:=s.heap.erase i}
  let c := d.put 0 (front ts)
  let v := c.put 6 (flagWord (front ts))
  have move : (assign (.copy 3 0) : Code).exec d=some c := by simp [assign,Script.exec,Atom.exec,Assignment.eval,c,show d.reg 3=_ from after_]
  have fl : flag.exec c=some v := flag_exec c nil_
  have ev : advance.exec d=some v := by simp [advance,Script.exec,move,fl]
  have smaller : d.size≤s.size := by change (s.heap.erase i).keys.card≤_;rw [Finmap.keys_erase];exact Finset.card_erase_le
  exact ⟨v,(Routine.seq_runs 0 (release_runs s ptr live) (advance.sound 0 ev).1).mono (by decide)
    (by omega),rfl,rfl,nil_,rfl⟩

def work (ts : List Shape) := ts.flatMap Shape.names

private theorem step_runs (s : Mem) (p : Shape) (ts : List Shape) (rep : p.Valid s.heap)
    (others : ∀ t∈ts,t.Valid s.heap) (unique : (work (p::ts)).Nodup)
    (list : Threads s.heap (p::ts)) (ok : Ready s (p::ts)) :
    ∃ u next,body.Runs s u 26 s.size ∧ Ready u next ∧ Threads u.heap next ∧
      (∀ t∈next,t.Valid u.heap) ∧ work (p::ts)=p.root :: work next ∧
      u.heap.lookup p.root=none ∧ (∀ j∉work (p::ts),u.heap.lookup j=s.heap.lookup j) ∧ u.size+1=s.size := by
  obtain ⟨⟨r,lk,trail⟩,remainder⟩ := list
  let m := (s.put 2 (r 0)).put 3 (front ts)
  have ev : readNode.exec s=some m := by
    simp [readNode,ops,Script.exec,Atom.exec,Store.put,Function.update,ok.1,front,lk,trail,m]
  have vptr : m.reg 0=.ptr p.root := ok.1
  have z : m.reg 1=.nil := ok.2.1
  have live : p.root∈s.heap.keys := Finmap.mem_of_lookup_eq_some lk
  have dis {j} (hj : j ∈ p.names) : j ∉ work ts := by
    exact (List.nodup_append'.mp (show (p.names++work ts).Nodup from unique)).2.2 hj
  have rootInside {t} (ht : t∈ts) : t.root∈work ts := List.mem_flatMap.mpr ⟨t,ht,t.root_mem⟩
  cases p with
  | tip i =>
    obtain ⟨q,read,tag⟩ := rep
    obtain rfl := Option.some.inj (lk.symm.trans read)
    have which : (Comparison.equal 2 1).target m=some true := by simp [Comparison.target,show m.reg 2=_ from tag,z]
    have branch : (Script.branch (.equal 2 1) .skip stitch).exec m=some m := by simp [Script.exec,which]
    obtain ⟨u,end_,heap,ready⟩ := finish_runs m ts vptr live rfl z
    change u.heap=s.heap.erase i at heap
    have tr := Routine.seq_runs 0 (readNode.sound 0 ev).1 (Routine.seq_runs 0
      ((Script.branch (.equal 2 1) .skip stitch).sound 0 branch).1 end_)
    have absent : i∉work ts := dis List.mem_cons_self
    have size := Finset.card_erase_add_one live
    refine ⟨u,ts,tr.mono (by decide) (by simp [m,Store.size,Store.put]),ready,?_,?_,rfl,?_,?_,?_⟩
    · apply remainder.transport;intro t ht row lr
      have ne : t.root≠i := fun eq => absent (eq ▸ rootInside ht)
      rw [heap,Finmap.lookup_erase_ne ne];exact lr
    · intro t ht;rw [heap]
      exact (others _ ht).erase (fun hit => absent (List.mem_flatMap.mpr ⟨_,ht,hit⟩))
    · change u.heap.lookup i=none
      rw [heap,Finmap.lookup_erase]
    · intro j hj
      have ne : j≠i := fun eq => hj (eq ▸ List.mem_cons_self)
      rw [heap,Finmap.lookup_erase_ne ne]
    · change u.heap.keys.card+1=_;rw [heap,Finmap.keys_erase];exact size
  | fork i l q =>
    obtain ⟨⟨v,read,tag,left,right⟩,lr,qr⟩ := rep
    obtain rfl := Option.some.inj (lk.symm.trans read)
    let next := l::q::ts
    have flat : work (.fork i l q::ts)=i::work next := by simp [work,Shape.names,next,List.append_assoc]
    have no : i∉work next := (List.nodup_cons.mp (flat ▸ unique)).1
    have distinct : (l.names++q.names++work ts).Nodup := by simpa [work,next,List.append_assoc] using (List.nodup_cons.mp (flat ▸ unique)).2
    have separate : List.Disjoint l.names q.names := (List.nodup_append'.mp (List.nodup_append'.mp distinct).1).2.2
    have neq : l.root ≠ q.root := fun eq => separate l.root_mem (eq ▸ q.root_mem)
    have both {j} (hj : j∈l.names ∨ j∈q.names) : j≠i ∧ j∉work ts := by
      have mem : j∈(Shape.fork i l q).names := List.mem_cons_of_mem _ (List.mem_append.mpr hj)
      exact ⟨fun eq => no (eq ▸ (by simpa [work,next] using (show j∈l.names++q.names++work ts from List.mem_append_left _ (List.mem_append.mpr hj)))),dis mem⟩
    obtain ⟨L,ld⟩ := lr.get
    obtain ⟨R,rd⟩ := qr.get
    let h₁ := thread s.heap q.root R (front ts)
    let h₂ := thread h₁ l.root L (.ptr q.root)
    have ll : h₁.lookup l.root=some L := (Finmap.lookup_insert_of_ne _ neq).trans ld
    let v := (((m.put 4 (.ptr l.root)).put 5 (.ptr q.root)).put 3 (.ptr l.root))
    let b : Mem := {v with heap:=h₂}
    have branch : (Script.branch (.equal 2 1) .skip stitch).exec m=some b := by
      have which : (Comparison.equal 2 1).target m=some false := by simp [Comparison.target,show m.reg 2=r 0 from rfl,z,tag]
      simp only [Script.exec,which,Option.bind_some,Bool.false_eq_true,↓reduceIte]
      simp [stitch,ops,Script.exec,Atom.exec,Assignment.eval,Store.put,Function.update,m,v,b,h₁,h₂,thread,
        ok.1,front,lk,left,right,rd,ld,Finmap.lookup_insert_of_ne _ neq]
    have ir := (both (.inr q.root_mem)).1
    have il := (both (.inl l.root_mem)).1
    have same {j} (a : j ≠ l.root) (c : j ≠ q.root) : h₂.lookup j=s.heap.lookup j :=
      (Finmap.lookup_insert_of_ne _ a).trans (Finmap.lookup_insert_of_ne _ c)
    have ib : i∈b.heap.keys := Finmap.mem_of_lookup_eq_some ((same il.symm ir.symm).trans lk)
    obtain ⟨u,end_,heap,ready⟩ := finish_runs b next vptr ib rfl z
    have kk : h₂.keys=s.heap.keys := by
      ext j;simp [h₂,h₁,thread,Finmap.mem_keys];grind [Finmap.mem_of_lookup_eq_some ld,Finmap.mem_of_lookup_eq_some rd]
    have bs : b.size=s.size := congrArg Finset.card kk
    change u.heap=h₂.erase i at heap
    have tr := Routine.seq_runs 0 (readNode.sound 0 ev).1 (Routine.seq_runs 0
      ((Script.branch (.equal 2 1) .skip stitch).sound 0 branch).1 end_)
    refine ⟨u,next,tr.mono (by decide) (by change max s.size (max s.size b.size)≤_;omega),ready,?_,?_,flat,?_,?_,?_⟩
    · have lnew : u.heap.lookup l.root=some (Function.update L 1 (.ptr q.root)) := by
        rw [heap,Finmap.lookup_erase_ne il];exact Finmap.lookup_insert _
      have rnew : u.heap.lookup q.root=some (Function.update R 1 (front ts)) := by
        rw [heap,Finmap.lookup_erase_ne ir];exact (Finmap.lookup_insert_of_ne _ neq.symm).trans (Finmap.lookup_insert _)
      refine ⟨⟨_,lnew,rfl⟩,⟨_,rnew,rfl⟩,remainder.transport ?_⟩
      intro t ht row orig
      have m := rootInside ht
      have a : t.root≠i := fun eq => dis List.mem_cons_self (eq ▸ m)
      have c : t.root≠l.root := fun eq => (both (.inl l.root_mem)).2 (eq ▸ m)
      have d : t.root≠q.root := fun eq => (both (.inr q.root_mem)).2 (eq ▸ m)
      rw [heap,Finmap.lookup_erase_ne a];exact (same c d).trans orig
    · intro t ht
      have m : t.Valid s.heap := by
        rcases List.mem_cons.mp ht with rfl|ht
        · exact lr
        · rcases List.mem_cons.mp ht with rfl|ht
          · exact qr
          · exact others _ ht
      rw [heap]
      exact ((m.thread rd _).thread ll _).erase (fun hit => no (List.mem_flatMap.mpr ⟨t,ht,hit⟩))
    · change u.heap.lookup i=none
      rw [heap,Finmap.lookup_erase]
    · intro j out
      rw [flat] at out
      have ni : j≠i := fun eq => out (eq ▸ List.mem_cons_self)
      have holes {t : Shape} (ht : t∈next) : j≠t.root := fun e => out (List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨t,ht,e ▸ t.root_mem⟩))
      rw [heap,Finmap.lookup_erase_ne ni];exact same (holes List.mem_cons_self) (holes (by simp [next]))
    · change u.heap.keys.card+1=_;rw [heap,Finmap.keys_erase];exact (Finset.card_erase_add_one ib).trans bs

private theorem loop_runs (s : Mem) (ts : List Shape) (valid : ∀ t∈ts,t.Valid s.heap)
    (unique : (work ts).Nodup) (threads : Threads s.heap ts) (ready : Ready s ts) :
    ∃ u,loop.Runs s u (28*(work ts).length+1) s.size ∧
      (∀ j,u.heap.lookup j=if j∈work ts then none else s.heap.lookup j) ∧
      u.size+(work ts).length=s.size := by
  generalize en : (work ts).length=n
  induction n using Nat.strong_induction_on generalizing s ts with
  | h n ih =>
    cases ts with
    | nil =>
      obtain rfl : n=0 := en.symm
      have test_ : (Comparison.equal 6 1).target s=some false := by
        simp [Comparison.target,ready.2.1,ready.2.2,flagWord,front]
      exact ⟨s,(Routine.while_done (body:=body) (reg:=0) test_).mono (by decide) le_rfl,
        fun _ => by simp [work],by simp⟩
    | cons p ts =>
      obtain ⟨v,next,step,rdy,ths,rest,eq,lost,keep,sz⟩ := step_runs s p ts (valid _ List.mem_cons_self)
        (fun t ht => valid t (List.mem_cons_of_mem _ ht)) unique threads ready
      have nd := List.nodup_cons.mp (eq ▸ unique)
      have len : (work next).length+1=n := by simpa [eq] using en
      obtain ⟨u,tr,spec,size⟩ := ih (work next).length (by omega) v next rest nd.2 ths rdy rfl
      have test_ : (Comparison.equal 6 1).target s=some true := by
        simp [Comparison.target,ready.2.1,ready.2.2,flagWord,front]
      refine ⟨u,(Routine.while_step test_ step tr).mono (by omega) (by omega),?_,by omega⟩
      intro j
      rw [spec,eq]
      by_cases more : j∈work next
      · simp [more]
      · by_cases atRoot : j=p.root
        · subst j;simp [more,lost]
        · have no : j∉work (p::ts) := by simp [eq,more,atRoot]
          simp [more,atRoot,keep j no]

def init : Code := ops [.assignment (.clear 1), .write 0 1 1,.assignment (.clear 6)]
def program : Routine 8 4 := .seq 0 (init.code 0) loop

/-- Detaching one owned directory needs no additional live row. The run
returns each of its distinct routing records to the allocator. -/
theorem free_runs (s : Mem) (t : Shape) (valid : t.Valid s.heap) (unique : t.names.Nodup)
    (start : s.reg 0=.ptr t.root) :
    ∃ u,program.Runs s u (28*t.names.length+8) s.size ∧
      (∀ j,u.heap.lookup j=if j∈t.names then none else s.heap.lookup j) ∧
      u.size+t.names.length=s.size := by
  obtain ⟨r,lk⟩ := valid.get
  let h := thread s.heap t.root r .nil
  let v : Mem := { (s.put 1 .nil).put 6 .nil with heap:=h }
  have ev : init.exec s=some v := by
    simp [init,ops,Script.exec,Atom.exec,Assignment.eval,Store.put,Function.update,start,lk,v,h,thread]
  have sz : v.size=s.size := by
    apply congrArg Finset.card
    ext i;simp [v,h,thread,Finmap.mem_keys];grind [Finmap.mem_of_lookup_eq_some lk]
  have vt := valid.thread lk .nil
  have ts : Threads v.heap [t] := ⟨⟨_,Finmap.lookup_insert _,rfl⟩,trivial⟩
  have ready : Ready v [t] := ⟨start,rfl,rfl⟩
  obtain ⟨u,run,spec,size⟩ := loop_runs v [t] (by simpa using vt) (by simpa [work] using unique) ts ready
  simp only [work,List.flatMap_cons,List.flatMap_nil,List.append_nil] at spec size run
  have bound : init.cost≤6 := by decide
  refine ⟨u,(Routine.seq_runs 0 (init.sound 0 ev).1 run).mono (by omega) (by omega),?_,by omega⟩
  intro j;rw [spec]
  by_cases hit : j∈t.names
  · simp [hit]
  · simp only [hit,ite_false]
    exact Finmap.lookup_insert_of_ne _ (show j ≠ t.root from fun e => hit (e ▸ t.root_mem))

private theorem Shape.Valid.live {h : Heap 4} {t : Shape} (rep : t.Valid h) (j : ℕ)
    (mem : j ∈ t.names) : j∈h.keys := by
  induction t with
  | tip i =>
    obtain rfl : j=i := by simpa [Shape.names] using mem
    obtain ⟨_,lk,_⟩ := rep;exact Finmap.mem_of_lookup_eq_some lk
  | fork i l r il ir =>
    rcases List.mem_cons.mp mem with eq|mem
    · subst j;obtain ⟨_,lk,_⟩ := rep.1;exact Finmap.mem_of_lookup_eq_some lk
    · rcases List.mem_append.mp mem with hl|hr
      · exact il rep.2.1 hl
      · exact ir rep.2.2 hr

private theorem keep_live {h k : Heap 4} (keep : ∀ i v,h.lookup i=some v → k.lookup i=some v)
    {j} (mem : j∈h.keys) : j∈k.keys := by
  obtain ⟨v,lk⟩ := Option.isSome_iff_exists.mp (Finmap.lookup_isSome.mpr (Finmap.mem_keys.mp mem))
  exact Finmap.mem_of_lookup_eq_some (keep _ _ lk)

private theorem fresh_absent (h : Heap 4) : fresh h∉h.keys :=
  fun mem => Nat.not_succ_le_self _ (Finset.le_sup (f:=Nat.succ) mem)

/-- The constructor gives disjoint physical ownership of precisely the
new directory nodes, independently of aliasing among child handles. -/
theorem image_shape {α : Type} (handle : α → ℕ) (h : Heap 4) (p : RecordKeys.Page α) :
    let (out,root) := materialize handle h p
    ∃ t : Shape,t.root=root ∧ t.Valid out ∧ t.names.Nodup ∧
      (∀ i∈t.names,i∉h.keys) ∧ t.names.length+1=2*QueryPageMachine.leaves p := by
  induction p generalizing h with
  | tip a =>
    refine ⟨.tip (fresh h),rfl,⟨_,Finmap.lookup_insert _,rfl⟩,by simp [Shape.names],?_,rfl⟩
    intro i mem;obtain rfl : i=fresh h := by simpa [Shape.names] using mem
    exact fresh_absent h
  | fork lo hi a b l r il ir =>
    let left := materialize handle h l
    let right := materialize handle left.1 r
    let cut := QueryPageMachine.separator a b
    let words := row (.scalar cut.num) (.scalar cut.den) (.ptr left.2) (.ptr right.2)
    obtain ⟨L,rl,vl,nl,fl,cl⟩ := il h
    obtain ⟨R,rr,vr,nr,fr,cr⟩ := ir left.1
    have kl := (materialize_spec handle h l).2.1
    have kr := (materialize_spec handle left.1 r).2.1
    have kp := (insert_fresh right.1 words).1
    have liveL {j} (inL : j∈L.names) : j∈right.1.keys := keep_live kr (vl.live _ inL)
    have liveR {j} (inR : j∈R.names) : j∈right.1.keys := vr.live _ inR
    have absent := fresh_absent right.1
    have nonnull : words 0 ≠ Word.nil := by change Word.scalar _ ≠ Word.nil; simp
    refine ⟨.fork (fresh right.1) L R,rfl,⟨⟨words,Finmap.lookup_insert _,nonnull,?_,?_⟩,
      (vl.mono kr).mono kp,vr.mono kp⟩,?_,?_,?_⟩
    · change Word.ptr left.2 = Word.ptr L.root;rw [rl]
    · change Word.ptr right.2 = Word.ptr R.root;rw [rr]
    · apply List.nodup_cons.mpr
      refine ⟨fun mem => absent (List.mem_append.mp mem |>.elim liveL liveR),List.nodup_append'.mpr ⟨nl,nr,?_⟩⟩
      intro j inL inR;exact fr j inR (vl.live _ inL)
    · intro j mem hj
      rcases List.mem_cons.mp mem with eq|sub
      · subst j;exact absent (keep_live kr (keep_live kl hj))
      · rcases List.mem_append.mp sub with inL|inR
        · exact fl j inL hj
        · exact fr j inR (keep_live kl hj)
    · simp only [Shape.names,List.length_cons,List.length_append,QueryPageMachine.leaves];omega

/-- Starting with just the root address restores the caller's exact heap
after a directory image is detached, even when child handles coincide. -/
theorem reclaim_materialized {α : Type} (handle : α → ℕ) (h : Heap 4) (p : RecordKeys.Page α)
    (reg : Fin 8 → Word) (start : reg 0=.ptr (materialize handle h p).2) :
    let s : Mem := ⟨reg,(materialize handle h p).1⟩
    ∃ u,program.Runs s u (56*QueryPageMachine.leaves p+8) s.size ∧ u.heap=h := by
  let s : Mem := ⟨reg,(materialize handle h p).1⟩
  obtain ⟨t,root,valid,unique,outside,len⟩ := image_shape handle h p
  obtain ⟨u,run,look,sz⟩ := free_runs s t valid unique (by rw [root];exact start)
  obtain ⟨_,keep,card⟩ := materialize_spec handle h p
  have kept (i : ℕ) (r : Fin 4 → Word) (old : h.lookup i=some r) : u.heap.lookup i=some r := by
    have mem := Finmap.mem_of_lookup_eq_some old
    rw [look]; simp only [show i∉t.names from fun m => outside i m mem,ite_false]
    exact keep _ _ old
  have sub : h.keys⊆u.heap.keys := fun _ => keep_live kept
  have eq : h.keys=u.heap.keys := by
    apply Finset.eq_of_subset_of_card_le sub
    change s.size+1=h.keys.card+2*QueryPageMachine.leaves p at card
    change u.heap.keys.card+t.names.length=s.size at sz
    omega
  refine ⟨u,run.mono (by omega) le_rfl,Finmap.ext_lookup (fun i => ?_)⟩
  cases old : h.lookup i with
  | some r => exact kept _ _ old
  | none =>
    apply Finmap.lookup_eq_none.mpr
    intro mem
    exact Finmap.lookup_eq_none.mp old (Finmap.mem_keys.mp (eq ▸ Finmap.mem_keys.mpr mem))

end DCH.IntervalTree.Sentinels.Symbolic.RecordKeys.DirectoryRetireMachine
