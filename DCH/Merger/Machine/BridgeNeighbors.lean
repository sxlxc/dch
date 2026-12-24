module

public import DCH.Merger.Machine.BridgeSamples

/-! Read a local bridge test from the two physical source threads. A
facing endpoint truncates its half-chain in the inward direction. End
and singleton candidates use the same code. -/

@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.BridgeCode
open PointerMachine SourceSplice FingerTree.Code
open scoped Classical

def word (x : Option Cell) := (x.map (fun q => Word.ptr q.addr)).getD .nil

structure Position.Valid (h : Storage) (p : Position) : Prop where
  own : HasPayload h p.point
  pred : ∀ q∈p.prev,HasPayload h q
  succ : ∀ q∈p.next,HasPayload h q
  before : FingerTree.Code.read h p.point.addr 8=some (word p.prev)
  after_ : FingerTree.Code.read h p.point.addr 1=some (word p.next)

theorem Position.fromThread {h : Storage} {root a pre post} (m : Thread h root (pre++a::post)) :
    (Position.mk a pre.getLast? post.head?).Valid h := by
  have near := m.neighbors
  refine ⟨SourceSplice.Chain.hasPayload m.cells (List.mem_append_right _ List.mem_cons_self),
    fun q x => SourceSplice.Chain.hasPayload m.cells (List.mem_append_left _ (List.mem_of_mem_getLast? x)),
    fun q x => SourceSplice.Chain.hasPayload m.cells (List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_of_mem_head? x))),?_,?_⟩
  · simpa only [word,lastAddr,ptr,Option.map_map,Function.comp_def] using near.1
  · simpa only [word,headAddr,ptr,Option.map_map,Function.comp_def] using near.2

def clipped (p : Position) (right : Bool) (limit : Word) : Position :=
  if Word.ptr p.point.addr=limit then
    if right then {p with prev:=none} else {p with next:=none}
  else p

def pick (cursor field dst : Reg) (f : Fin 9) (limit : Option Reg) : Code :=
  let source := load cursor f dst
  let clippedRead := match limit with | none => source | some k => .branch (.equal cursor k) (assign (.clear dst)) source
  .seq clippedRead (.branch (.equal dst field) (assign (.copy cursor dst)) .skip)

def chosen (p : Cell) (raw : Option Cell) (test : Bool) := if test then p else raw.getD p

theorem pick_exec (s : Mem) (cursor null dst : Reg) (f : Fin 9) (limit : Option Reg) (p : Cell) (raw : Option Cell)
    (ref : s.reg cursor=.ptr p.addr) (nil_ : s.reg null=.nil) (neq : cursor≠dst) (neq' : null≠dst)
    (link : FingerTree.Code.read s.heap p.addr f=some (word raw)) :
    let cut := limit.any (fun k => decide (s.reg cursor=s.reg k))
    (pick cursor null dst f limit).exec s=some (s.put dst (.ptr (chosen p raw cut).addr)) := by
  obtain ⟨row,lk,field⟩ := fetch link
  cases limit with
  | none =>
    cases raw <;> simp [pick,load,assign,Script.exec,Atom.exec,Assignment.eval,Comparison.target,ref,lk,field,
      word,chosen,Store.put,nil_,Function.update_of_ne neq',Function.update_of_ne neq]
  | some k =>
    by_cases hit : Word.ptr p.addr=s.reg k
    · simp [pick,assign,Script.exec,Atom.exec,Assignment.eval,Comparison.target,ref,hit,nil_,chosen,Store.put,
        Function.update_of_ne neq',Function.update_of_ne neq]
    · cases raw <;> simp [pick,assign,load,Script.exec,Atom.exec,Assignment.eval,Comparison.target,ref,hit,lk,field,word,
        chosen,Store.put,Function.update_of_ne neq',Function.update_of_ne neq,nil_]

def pickAt (i : Fin 6) : Code :=
  match i.val with
  | 0 => assign (.copy 0 (nodeReg i))
  | 1 => assign (.copy 1 (nodeReg i))
  | 2 => pick 0 5 (nodeReg i) 8 none
  | 3 => pick 0 5 (nodeReg i) 1 (some 2)
  | 4 => pick 1 5 (nodeReg i) 8 (some 3)
  | _ => pick 1 5 (nodeReg i) 1 none

structure Active (s : Mem) (a b : Position) (l r : Word) (z : ℝ) : Prop where
  left : s.reg 0=.ptr a.point.addr
  right : s.reg 1=.ptr b.point.addr
  leftEnd : s.reg 2=l
  rightEnd : s.reg 3=r
  divider : s.reg 4=.scalar (2*z)
  nil_ : s.reg 5=.nil
  zero : s.reg 19=.scalar 0

theorem near_cell (s : Mem) (a b : Position) (l r : Word) (z : ℝ) (active : Active s a b l r z)
    (av : a.Valid s.heap) (bv : b.Valid s.heap) (i : Fin 6) :
    (pickAt i).exec s = some (s.put (nodeReg i) (.ptr ((neighbors (clipped a false l) (clipped b true r) i).addr))) := by
  have lprev : (clipped a false l).prev=a.prev := by unfold clipped;split <;> rfl
  have rnext : (clipped b true r).next=b.next := by unfold clipped;split <;> rfl
  have lp : (clipped a false l).point=a.point := by unfold clipped;split <;> rfl
  have rp : (clipped b true r).point=b.point := by unfold clipped;split <;> rfl
  have pickLeft (f) (o : Option Reg) {raw : Option Cell} (h : FingerTree.Code.read s.heap a.point.addr f=some (word raw)) :=
    pick_exec s 0 5 (nodeReg i) f o a.point raw active.left active.nil_ (by intro t;have := congrArg Fin.val t;change 0=10+i.val at this;omega)
      (by intro t;have := congrArg Fin.val t;change 5=10+i.val at this;omega) h
  have pickRight (f) (o : Option Reg) {raw : Option Cell} (h : FingerTree.Code.read s.heap b.point.addr f=some (word raw)) :=
    pick_exec s 1 5 (nodeReg i) f o b.point raw active.right active.nil_ (by intro t;have := congrArg Fin.val t;change 1=10+i.val at this;omega)
      (by intro t;have := congrArg Fin.val t;change 5=10+i.val at this;omega) h
  fin_cases i
  · simp [pickAt,neighbors,assign,Script.exec,Atom.exec,Assignment.eval,active.left,lp]
  · simp [pickAt,neighbors,assign,Script.exec,Atom.exec,Assignment.eval,active.right,rp]
  · simpa [pickAt,neighbors,lprev,lp,chosen] using pickLeft 8 none av.before
  · by_cases h : Word.ptr a.point.addr=l <;>
      simpa [pickAt,neighbors,clipped,h,active.left,active.leftEnd,chosen] using pickLeft 1 (some 2) av.after_
  · by_cases h : Word.ptr b.point.addr=r <;>
      simpa [pickAt,neighbors,clipped,h,active.right,active.rightEnd,chosen] using pickRight 8 (some 3) bv.before
  · simpa [pickAt,neighbors,rnext,rp,chosen] using pickRight 1 none bv.after_

end DCH.Merger.Physical.BridgeCode
