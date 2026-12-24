module

public import DCH.Merger.Machine.PhysicalChain
import Mathlib.Tactic

/-! A threaded stack scan of the upper hull. A pending cell's field six
is the next input in descending order. Stack links use field five, and
the point base in field zero is retained for each published locator. -/

@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.ScanMachine
open PointerMachine FingerTree.Code FingerTree.Code.Flow

def blocks (b : Fin 10) : Block (Fin 10) :=
  match b.val with
  | 0 => ⟨[],.equal 0 2 9 1⟩
  | 1 => ⟨[],.equal 1 2 6 2⟩
  | 2 => ⟨[.read 0 0 4,.read 1 0 5,.read 4 0 6,.read 5 0 7],.equal 6 7 3 4⟩
  | 3 => ⟨[.read 4 1 8,.read 5 1 9],.less 9 8 8 7⟩
  | 4 => ⟨[.read 1 5 3],.equal 3 2 6 5⟩
  | 5 => ⟨[.read 3 0 8,.read 4 1 9,.read 5 1 4,.read 8 1 5,
      .arithmetic .sub 5 4 5,.arithmetic .sub 7 6 6,.arithmetic .mul 5 6 6,
      .arithmetic .sub 4 9 4,.read 8 0 5,.arithmetic .sub 5 7 5,.arithmetic .mul 4 5 5],.less 6 5 6 8⟩
  | 6 => ⟨[.put ⟨0,5,1⟩,.copy 0 1,.read 0 6 0],.go 0⟩
  | 7 => ⟨[.read 0 6 0],.go 0⟩
  | 8 => ⟨[.read 1 5 1],.go 1⟩
  | _ => ⟨[],.stop⟩

abbrev At (b : Fin 10) (m : Memory) := state blocks (entry blocks b) m
abbrev Run (b c : Fin 10) (m n : Memory) (k : ℕ) := Trace (machine blocks) (At b m) (At c n) k m.heap.keys.card

theorem compose {b c d : Fin 10} {m n z : Memory} {k t : ℕ} (a : Run b c m n k)
    (s : Run c d n z t) (same : n.heap.keys = m.heap.keys) : Run b d m z (k+t) := by
  simpa [same] using a.then_ s

def _root_.DCH.FingerTree.Code.Memory.set (m : Memory) (r : Fin 10) (w : Word) : Memory := {m with regs := Function.update m.regs r w}

def result : Scan.Action → Fin 10
  | .keep => 6
  | .dropNew => 7
  | .dropHead => 8

structure Same (m n : Memory) : Prop where
  heap : n.heap=m.heap
  regs : ∀ i, i.val < 3 → n.regs i=m.regs i

theorem Same.trans {a b c : Memory} (ab : Same a b) (bc : Same b c) : Same a c :=
  ⟨bc.heap.trans ab.heap,fun i hi => (bc.regs i hi).trans (ab.regs i hi)⟩

private theorem turn {q p r : Cell} {rs : List Cell} {m : Memory} (c : Chain m.heap 5 (r::rs))
    (pb : Base m.heap p) (qb : Base m.heap q) (cursor : m.regs 3 = .ptr r.addr)
    (a : m.regs 4 = .ptr p.base) (b : m.regs 5 = .ptr q.base)
    (px : m.regs 6 = .scalar p.point.1) (qx : m.regs 7 = .scalar q.point.1) :
    ∃ n, Run 5 (if Scan.strictTurn p.point q.point r.point then 6 else 8) m n 12 ∧ Same m n := by
  obtain ⟨row,lk,base,_,⟨rb,live,rx,ry⟩,_⟩ := c
  obtain ⟨pr,pread,_,py⟩ := pb
  obtain ⟨qr,qread,_,qy⟩ := qb
  let n := (((((((((((Memory.set m 8 (.ptr r.base)).set 9 (.scalar p.point.2)).set 4 (.scalar q.point.2)).set
    5 (.scalar r.point.2)).set 5 (.scalar (r.point.2-q.point.2))).set 6 (.scalar (q.point.1-p.point.1))).set
    6 (.scalar ((r.point.2-q.point.2)*(q.point.1-p.point.1)))).set 4 (.scalar (q.point.2-p.point.2))).set
    5 (.scalar r.point.1)).set 5 (.scalar (r.point.1-q.point.1))).set 5
    (.scalar ((q.point.2-p.point.2)*(r.point.1-q.point.1))))
  have seg := block blocks (b:=5) (dst:=if Scan.strictTurn p.point q.point r.point then 6 else 8) (m:=m) (n:=n)
    (by simp [blocks,runOps,Op.apply,Arithmetic.eval,cursor,lk,base,a,b,pread,qread,live,px,qx,py,qy,rx,ry,n,
        Memory.set,Function.update])
    (by simp [blocks,Jump.target,n,Memory.set,Function.update,Scan.strictTurn])
  refine ⟨n,by simpa [blocks,Op.allocations] using seg,⟨rfl,?_⟩⟩
  intro i hi
  simp [n,Memory.set,Function.update,show i≠4 by omega,show i≠5 by omega,show i≠6 by omega,show i≠8 by omega,show i≠9 by omega]

theorem branch {p q : Cell} {ps tail : List Cell} {m : Memory} (src : Chain m.heap 6 (p::ps))
    (stack : Chain m.heap 5 (q::tail)) (pc : m.regs 0=.ptr p.addr) (sc : m.regs 1=.ptr q.addr) (null : m.regs 2=.nil) :
    ∃ n, Run 1 (result (Scan.action p.point q.point (tail.map Cell.point))) m n 20 ∧ Same m n := by
  obtain ⟨pRow,pl,pBase,_,bp,_⟩ := src
  obtain ⟨qRow,ql,qBase,next,bq,body⟩ := stack
  obtain ⟨pr,pread,px,py⟩ := bp
  obtain ⟨qr,qread,qx,qy⟩ := bq
  let a := (((Memory.set m 4 (.ptr p.base)).set 5 (.ptr q.base)).set 6 (.scalar p.point.1)).set 7 (.scalar q.point.1)
  have test := block blocks (b:=1) (dst:=2) (m:=m) (n:=m) rfl (by simp [blocks,Jump.target,sc,null])
  have t : Run 1 2 m m 1 := by simpa [blocks] using test
  have read := block blocks (b:=2) (dst:=if p.point.1=q.point.1 then 3 else 4) (m:=m) (n:=a)
    (by simp [blocks,runOps,Op.apply,pc,sc,pl,ql,pBase,qBase,pread,qread,px,qx,a,Memory.set,Function.update])
    (by simp [blocks,Jump.target,a,Memory.set,Function.update])
  have start : Run 1 (if p.point.1=q.point.1 then 3 else 4) m a 6 :=
    compose t (by simpa [blocks,Op.allocations] using read) rfl
  have stable : Same m a := ⟨rfl,fun i hi => by
    simp [a,Memory.set,Function.update,show i≠4 by omega,show i≠5 by omega,show i≠6 by omega,show i≠7 by omega]⟩
  by_cases same : p.point.1=q.point.1
  · rw [ite_eq_left same] at start
    let b := (Memory.set a 8 (.scalar p.point.2)).set 9 (.scalar q.point.2)
    have rd := block blocks (b:=3) (dst:=if q.point.2<p.point.2 then 8 else 7) (m:=a) (n:=b)
      (by simp [blocks,runOps,Op.apply,a,b,Memory.set,Function.update,pread,qread,py,qy])
      (by simp [blocks,Jump.target,b,Memory.set,Function.update])
    have exit_ := compose start (show Run 3 _ a b 3 by simpa [blocks,Op.allocations] using rd) rfl
    refine ⟨b,?_,stable.trans ⟨rfl,fun i hi => by simp [b,Memory.set,Function.update,show i≠8 by omega,show i≠9 by omega]⟩⟩
    by_cases h : q.point.2<p.point.2
    · simpa [Scan.action,same,h.not_ge,result,h] using exit_.weaken (show 6+3 ≤ 20 by decide) le_rfl
    · simpa [Scan.action,same,le_of_not_gt h,result,h] using exit_.weaken (show 6+3 ≤ 20 by decide) le_rfl
  · rw [ite_eq_right same] at start
    let b := Memory.set a 3 (head tail)
    have link := block blocks (b:=4) (dst:=if head tail=.nil then 6 else 5) (m:=a) (n:=b)
      (by simp [blocks,runOps,Op.apply,a,b,Memory.set,Function.update,sc,ql,next])
      (by simp [blocks,Jump.target,b,a,Memory.set,Function.update,null])
    have mid := compose start (show Run 4 _ a b 2 by simpa [blocks,Op.allocations] using link) rfl
    have held : Same m b := stable.trans ⟨rfl,fun i hi => by simp [b,Memory.set,Function.update,show i≠3 by omega]⟩
    cases tail with
    | nil => exact ⟨b,by simpa [Scan.action,same,result,head] using mid.weaken (show 6+2≤20 by decide) le_rfl,held⟩
    | cons r rs =>
      obtain ⟨z,cmp,kept⟩ := turn (m:=b) (p:=p) (q:=q) body
        ⟨pr,pread,px,py⟩ ⟨qr,qread,qx,qy⟩ (by simp [b,Memory.set,head])
        (by simp [b,a,Memory.set,Function.update]) (by simp [b,a,Memory.set,Function.update])
        (by simp [b,a,Memory.set,Function.update]) (by simp [b,a,Memory.set,Function.update])
      have run := compose (show Run 1 5 m b 8 by simpa [head] using mid) cmp rfl
      refine ⟨z,?_,held.trans kept⟩
      by_cases h : Scan.strictTurn p.point q.point r.point <;> simpa [Scan.action,same,h,result] using run

end DCH.Merger.Physical.ScanMachine
