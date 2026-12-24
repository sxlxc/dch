module

public import DCH.IntervalTree.DirectoryMachine
public import DCH.Queries.Machine.Interface
public import DCH.Merger.Machine.BridgeScript
import Mathlib.Tactic

/-! Merge two optional right contacts and route the next arbitrary-time
query using the winning homogeneous parameter. A line of greater or equal
slope contributes infinity, even when its secondary returns a point. -/

@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ContactMerge
open PointerMachine IntervalTree Merger.Physical.BridgeCode
open IntervalTree.BTree.Addressed.DirectoryMachine
open scoped Classical

abbrev Reg := Fin 16
abbrev Mem (F : ℕ) := PointerMachine.Store 16 F
abbrev Code (F : ℕ) := Script 16 F

def ratio (q : Point) : Option Point → Option Ratio
  | none => none
  | some p => if h : p.1 < q.1 then some (.contact p q h) else none

theorem ratio_value (q : Point) (a : Option Point) : probeValue (ratio q a) = value q a := by
  cases a with
  | none => rfl
  | some p =>
    by_cases lt : p.1 < q.1
    · simpa only [ratio,dite_eq_left lt] using contact_value p q lt
    · simp [ratio,lt,probeValue,value,Parametric.lineBound]

def PointAt (s : Mem F) (tag x y : Reg) : Option Point → Prop
  | none => s.reg tag = .nil
  | some p => s.reg tag = .scalar 0 ∧ s.reg x = .scalar p.1 ∧ s.reg y = .scalar p.2

/-- Old accumulator in 9–11; the next secondary returns on the public ports. -/
def Acc (s : Mem F) (a : Option Point) := PointAt s 9 10 11 a

def Query (s : Mem F) (q : Point) := s.reg 6 = .scalar q.1 ∧ s.reg 7 = .scalar q.2

private def Slots (s : Mem F) (n d : Reg) : Option Ratio → Prop
  | none => s.reg n = .nil
  | some z => s.reg n = .scalar z.num ∧ s.reg d = .scalar z.den

def encode (tag x y n d : Reg) : Code F :=
  let top := assign (.clear n)
  .branch (.equal tag 3) top (.branch (.less x 6)
    (ops [.assignment (.arithmetic .sub 7 y n),.assignment (.arithmetic .sub 6 x d)]) top)

private def encoded (s : Mem F) (n d : Reg) : Option Ratio → Mem F
  | none => s.put n .nil
  | some z => (s.put n (.scalar z.num)).put d (.scalar z.den)

private theorem encoded_other (s : Mem F) (n d i : Reg) (z : Option Ratio) (hn : i ≠ n) (hd : i ≠ d) :
    (encoded s n d z).reg i = s.reg i := by cases z <;> simp [encoded,Store.put,hn,hd]

private theorem encoded_slots (s : Mem F) (n d : Reg) (z : Option Ratio) (ne : n ≠ d) :
    Slots (encoded s n d z) n d z := by cases z <;> simp [Slots,encoded,Store.put,ne]

private theorem encode_exec (s : Mem F) {q a} (tag x y n d : Reg) (source : PointAt s tag x y a)
    (qx : Query s q) (zero : s.reg 3 = .nil) (keep₁ : (6 : Reg) ≠ n) (keep₂ : x ≠ n) :
    (encode tag x y n d).exec s = some (encoded s n d (ratio q a)) := by
  cases a with
  | none =>
    change s.reg tag = .nil at source
    simp [encode,Script.exec,Comparison.target,assign,Atom.exec,Assignment.eval,source,zero,encoded,ratio]
  | some p =>
    obtain ⟨typed,px,py⟩ := source
    by_cases lt : p.1 < q.1 <;>
      simp [encode,Script.exec,Comparison.target,assign,ops,Atom.exec,Assignment.eval,Arithmetic.eval,
        typed,px,py,qx.1,qx.2,zero,lt,Store.put,keep₁,keep₂,ratio,Ratio.contact,encoded]

def keepOld : Code F := ops [.assignment (.copy 4 1),.assignment (.copy 5 2),.assignment (.copy 8 0)]
def takeNew : Code F := ops [.assignment (.copy 0 9),.assignment (.copy 1 10),.assignment (.copy 2 11),
  .assignment (.copy 12 1),.assignment (.copy 13 2),.assignment (.copy 8 0)]

def select : Code F :=
  .branch (.equal 12 3) keepOld (.branch (.equal 4 3) takeNew
    (.seq (ops [.assignment (.arithmetic .mul 12 5 14),.assignment (.arithmetic .mul 4 13 15)])
      (.branch (.less 14 15) takeNew keepOld)))

/-- Register 8 supplies the root of the next directory page. The merge
returns this cursor in 0 and prepares directory probe registers 1–3. -/
def merge : Code F := .seq (assign (.clear 3))
  (.seq (encode 9 10 11 4 5) (.seq (encode 0 1 2 12 13) select))

private def chosen (s t : Mem F) (q : Point) (a : Option Point) (z : Option Ratio) :=
  Acc t a ∧ Query t q ∧ t.heap = s.heap ∧ t.reg 0 = s.reg 8 ∧ Probe z (Store.base (R:=6) (K:=10) t).reg

private theorem finish_old (s : Mem F) {q a z} (stored : Acc s a) (query : Query s q)
    (null : s.reg 3 = .nil) (probe : Slots s 4 5 z) : ∃ t, keepOld.exec s = some t ∧ chosen s t q a z := by
  let t := ((s.put 1 (s.reg 4)).put 2 (s.reg 5)).put 0 (s.reg 8)
  refine ⟨t,by simp [keepOld,ops,Script.exec,Atom.exec,Assignment.eval,t,Store.put,Function.update],?_,
    ⟨query.1,query.2⟩,rfl,by simp [t,Store.put],?_⟩
  · cases a with
    | none => exact stored
    | some p => exact ⟨stored.1,stored.2.1,stored.2.2⟩
  · cases z with
    | none => exact ⟨null,by simpa [t,Store.base,Store.put,Slots] using probe⟩
    | some a => exact ⟨null,by simpa [t,Store.base,Store.put] using probe.1,by simpa [t,Store.base,Store.put] using probe.2⟩

private theorem finish_new (s : Mem F) {q a z} (stored : PointAt s 0 1 2 a) (query : Query s q)
    (null : s.reg 3 = .nil) (probe : Slots s 12 13 z) : ∃ t, takeNew.exec s = some t ∧ chosen s t q a z := by
  let saved := ((s.put 9 (s.reg 0)).put 10 (s.reg 1)).put 11 (s.reg 2)
  let t := ((saved.put 1 (s.reg 12)).put 2 (s.reg 13)).put 0 (s.reg 8)
  refine ⟨t,by simp [takeNew,ops,Script.exec,Atom.exec,Assignment.eval,t,saved,Store.put,Function.update],?_,
    ⟨query.1,query.2⟩,rfl,by simp [t,Store.put],?_⟩
  · cases a <;> simpa [Acc,PointAt,t,saved,Store.put] using stored
  · cases z with
    | none => exact ⟨null,by simpa [t,Store.base,Store.put,Slots] using probe⟩
    | some a => exact ⟨null,by simpa [t,Store.base,Store.put] using probe.1,by simpa [t,Store.base,Store.put] using probe.2⟩

private theorem select_exec (s : Mem F) {a b q} (old : Acc s a) (new_ : PointAt s 0 1 2 b) (query : Query s q)
    (zero : s.reg 3 = .nil) (pa : Slots s 4 5 (ratio q a)) (pb : Slots s 12 13 (ratio q b)) :
    ∃ t, select.exec s = some t ∧ chosen s t q (choose q a b) (ratio q (choose q a b)) := by
  have choice : choose q a b = if probeValue (ratio q b) < probeValue (ratio q a) then b else a := by
    simp only [choose,ratio_value]; split_ifs <;> first | rfl | order
  rw [choice]
  cases hb : ratio q b with
  | none =>
    rw [hb] at pb
    change s.reg 12 = .nil at pb
    simp only [probeValue,not_top_lt,ite_false]
    obtain ⟨t,ev,out⟩ := finish_old s old query zero pa
    exact ⟨t,by simp [select,Script.exec,Comparison.target,pb,zero,ev],out⟩
  | some b' =>
    rw [hb] at pb
    obtain ⟨nb,db⟩ := pb
    cases ha : ratio q a with
    | none =>
      rw [ha] at pa
      change s.reg 4 = .nil at pa
      simp only [probeValue,WithTop.coe_lt_top,ite_true]
      obtain ⟨t,ev,out⟩ := finish_new s (z:=some b') new_ query zero ⟨nb,db⟩
      exact ⟨t,by simp [select,Script.exec,Comparison.target,nb,pa,zero,ev],by simpa only [hb] using out⟩
    | some a' =>
      rw [ha] at pa
      obtain ⟨na,da⟩ := pa
      let w := (s.put 14 (.scalar (b'.num*a'.den))).put 15 (.scalar (a'.num*b'.den))
      have muls : (ops [.assignment (.arithmetic .mul 12 5 14),.assignment (.arithmetic .mul 4 13 15)]).exec s = some w := by
        simp [ops,Script.exec,Atom.exec,Assignment.eval,Arithmetic.eval,Store.put,Function.update,nb,da,na,db,w]
      have old' : Acc w a := by cases a <;> simpa [Acc,PointAt,w,Store.put] using old
      have new' : PointAt w 0 1 2 b := by cases b <;> simpa [PointAt,w,Store.put] using new_
      have query' : Query w q := ⟨query.1,query.2⟩
      have cmp : b'.value < a'.value ↔ b'.num*a'.den < a'.num*b'.den := div_lt_div_iff₀ b'.positive a'.positive
      simp only [probeValue,WithTop.coe_lt_coe,cmp]
      have dec : select.exec s = if b'.num*a'.den < a'.num*b'.den then takeNew.exec w else keepOld.exec w := by
        simp [select,Script.exec,Comparison.target,nb,na,zero,muls,w,Store.put]
      split_ifs with earlier
      · obtain ⟨t,ev,out⟩ := finish_new w (z:=some b') new' query' zero ⟨nb,db⟩
        exact ⟨t,by simpa only [dec,earlier,ite_true] using ev,by simpa [chosen,w,Store.put,hb] using out⟩
      · obtain ⟨t,ev,out⟩ := finish_old w (z:=some a') old' query' zero ⟨na,da⟩
        exact ⟨t,by simpa only [dec,earlier,ite_false] using ev,by simpa [chosen,w,Store.put,ha] using out⟩

/-- Exact `choose`, including its tie convention, and the directory's probe
for `value`. Query coordinates survive the merge and no record is allocated. -/
theorem merge_runs {s : Mem F} {q : Point} {a b : Option Point} (acc : Acc s a)
    (fresh : PointReply (K:=7) s b) (query : Query s q) :
    let answer := choose q a b
    ∃ t, ((merge (F:=F)).code 0).Runs s t 40 s.size ∧ Acc t answer ∧ Query t q ∧ t.heap = s.heap ∧
      t.reg 0 = s.reg 8 ∧ Probe (ratio q answer) (Store.base (R:=6) (K:=10) t).reg := by
  let u := s.put 3 .nil
  let x := ratio q a
  let y := ratio q b
  let v := encoded u 4 5 x
  let w := encoded v 12 13 y
  have args : Query u q := ⟨query.1,query.2⟩
  have old : PointAt u 9 10 11 a := by cases a <;> simpa [Acc,PointAt,u,Store.put] using acc
  have vreg (i : Reg) (h4 : i ≠ 4) (h5 : i ≠ 5) : v.reg i = u.reg i := encoded_other u 4 5 i x h4 h5
  have wreg (i : Reg) (h12 : i ≠ 12) (h13 : i ≠ 13) : w.reg i = v.reg i := encoded_other v 12 13 i y h12 h13
  have same (i : Reg) (h3 : i ≠ 3) (h4 : i ≠ 4) (h5 : i ≠ 5) (h12 : i ≠ 12) (h13 : i ≠ 13) :
      w.reg i = s.reg i := by rw [wreg _ h12 h13,vreg _ h4 h5]; simp [u,Store.put,h3]
  have vu : v.heap = u.heap := by cases hx : x <;> simp [v,hx,encoded,Store.put]
  have wv : w.heap = v.heap := by cases hy : y <;> simp [w,hy,encoded,Store.put]
  have preserved : w.heap = s.heap := wv.trans vu
  have root : w.reg 8 = s.reg 8 := same 8 (by decide) (by decide) (by decide) (by decide) (by decide)
  have null : u.reg 3 = .nil := by simp [u,Store.put]
  have qv : Query v q := by simpa [Query,vreg] using args
  have qw : Query w q := by simpa [Query,wreg] using qv
  have freshU : PointAt u 0 1 2 b := by
    cases b <;> simpa [PointAt,u,Store.put,PointReply,Argument,Pair,Store.base,port] using fresh
  have freshV : PointAt v 0 1 2 b := by cases b <;> simpa [PointAt,vreg] using freshU
  have freshW : PointAt w 0 1 2 b := by cases b <;> simpa [PointAt,wreg] using freshV
  have oldW : Acc w a := by cases a <;> simpa [Acc,PointAt,wreg,vreg] using old
  have vx : Slots v 4 5 x := encoded_slots u 4 5 x (by decide)
  have wx : Slots w 4 5 x := by cases hx : x <;> simpa [Slots,wreg,hx] using vx
  have wy : Slots w 12 13 y := encoded_slots v 12 13 y (by decide)
  have zeroV : v.reg 3 = .nil := (vreg _ (by decide) (by decide)).trans null
  have zeroW : w.reg 3 = .nil := (wreg _ (by decide) (by decide)).trans zeroV
  have init : (assign (.clear 3)).exec s = some u := rfl
  have one : (encode 9 10 11 4 5).exec u = some v := encode_exec u _ _ _ _ _ old args null (by decide) (by decide)
  have two : (encode 0 1 2 12 13).exec v = some w := encode_exec v _ _ _ _ _ freshV qv zeroV (by decide) (by decide)
  obtain ⟨t,ev,out⟩ := select_exec w oldW freshW qw zeroW wx wy
  have full : merge.exec s = some t := by simp [merge,Script.exec,init,one,two,ev]
  obtain ⟨reply,point,heap,cursor,probe⟩ := out
  exact ⟨t,(merge.sound 0 full).1.mono (by norm_num [merge,encode,select,takeNew,keepOld,ops,assign,Script.cost]) le_rfl,reply,point,heap.trans preserved,cursor.trans root,probe⟩

/-- The contact transition links the merge with a full directory lookup,
which consumes the probe in 1–3 while the answer and query stay in the high registers. -/
def route : Routine 16 4 := Routine.seq 0 ((merge (F:=4)).code 0) (program.bank 10)

theorem route_runs {α : Type*} {handle : BTree.Child α → ℕ} {page : BTree.Directory α} {addr : ℕ}
    {s : Mem 4} {q : Point} {a b : Option Point} (rep : Stored handle s.heap page addr) (root : s.reg 8 = .ptr addr)
    (acc : Acc s a) (fresh : PointReply (K:=7) s b) (query : Query s q) :
    let answer := choose q a b
    let child := selectChild (value q answer) page
    ∃ t, route.Runs s t (41 + 8*child.time) s.size ∧ t.reg 0 = .ptr (handle child.ret) ∧
      Acc t answer ∧ Query t q ∧ t.heap = s.heap := by
  obtain ⟨u,mergeRun,answer,args,heap,cursor,probe⟩ := merge_runs acc fresh query
  let narrow := Store.base (R:=6) (K:=10) u
  have next : narrow.reg 0 = .ptr addr := cursor.trans root
  have stored : Stored handle narrow.heap page addr := heap ▸ rep
  obtain ⟨v,read,kept,ptr,_⟩ := lookup_runs stored (ratio q (choose q a b)) next probe
  let saved := Store.extra (R:=6) (K:=10) u
  have tail := program.bank_runs saved read
  rw [Store.extend_base] at tail
  let t := v.extend saved
  have time := Routine.seq_runs 0 mergeRun tail
  have sz : narrow.size = s.size := congrArg (fun h : Finmap (fun _ : ℕ => Fin 4 → Word) => h.keys.card) heap
  refine ⟨t,?_,?_,?_,⟨?_,?_⟩,kept.trans heap⟩
  · simpa only [route,ratio_value,sz,max_self,Nat.reduceAdd] using time
  · change v.reg 0 = _
    simpa only [ratio_value] using ptr
  · cases z : choose q a b <;> rw [z] at answer
    · exact answer
    · exact ⟨answer.1,answer.2.1,answer.2.2⟩
  · exact args.1
  · exact args.2

end DCH.Primal.Physical.ContactMerge
