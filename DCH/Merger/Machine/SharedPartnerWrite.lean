module

public import DCH.Merger.Machine.SharedContactPartners
public import DCH.Merger.Machine.BridgeRequestGate
import Mathlib.Tactic

/-! Inspect one of the four linked endpoint pairs carried by a clipped
contact. Compare both actual source coordinates and both optional splice
bounds. A hit writes the opposite shell into field five of the new shell. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.SharedHandle.ContactPartners
open PointerMachine FingerTree.Code BridgeCode SourceSplice
open scoped Classical

def getY (src dst : Reg) : Code := .seq (load src 0 dst) (load dst 1 dst)

theorem getY_exec {s : Mem} {src dst : Reg} {c : Cell} (raw : HasPayload s.heap c) (ptr : s.reg src=.ptr c.addr) :
    (getY src dst).exec s=some ((s.put dst (.ptr c.base)).put dst (.scalar c.point.2)) := by
  obtain ⟨shell,coords,look,_,y⟩ := raw
  have a := read_exec (d:=dst) ptr shell
  have b := read_exec (s:=s.put dst (.ptr c.base)) (b:=dst) (d:=dst) (by simp [Store.put]) (f:=1) (i:=c.base)
    (x:=.scalar c.point.2) (by simpa only [Store.put,FingerTree.Code.read,look,Option.map_some] using congrArg some y)
  simp [getY,Script.exec,a,b]

def equalPoints : Code :=
  .seq (getX 70 30) <| .seq (getX 71 31) <| .seq (getY 70 32) <| .seq (getY 71 33) <|
    .branch (.equal 30 31) (.branch (.equal 32 33) (assign (.copy 70 18)) (assign (.clear 18))) (assign (.clear 18))

theorem equal_exec (s : Mem) {a b : Cell} (lp : s.reg 70=.ptr a.addr) (rp : s.reg 71=.ptr b.addr)
    (left : HasPayload s.heap a) (right : HasPayload s.heap b) :
    ∃ t,equalPoints.exec s=some t ∧ t.heap=s.heap ∧ t.reg 30=.scalar a.point.1 ∧
      t.reg 18=(if a.point=b.point then .ptr a.addr else .nil) ∧
      ∀ i : Reg,i∉[18,30,31,32,33] → t.reg i=s.reg i := by
  let a₁ := (s.put 30 (.ptr a.base)).put 30 (.scalar a.point.1)
  let b₁ := (a₁.put 31 (.ptr b.base)).put 31 (.scalar b.point.1)
  let a₂ := (b₁.put 32 (.ptr a.base)).put 32 (.scalar a.point.2)
  let b₂ := (a₂.put 33 (.ptr b.base)).put 33 (.scalar b.point.2)
  let w := if a.point=b.point then Word.ptr a.addr else Word.nil
  have ax : (getX 70 30).exec s=some a₁ := getX_exec left lp
  have bx : (getX 71 31).exec a₁=some b₁ := getX_exec right (show a₁.reg 71=.ptr b.addr from rp)
  have ay : (getY 70 32).exec b₁=some a₂ := getY_exec left (show b₁.reg 70=.ptr a.addr from lp)
  have by_ : (getY 71 33).exec a₂=some b₂ := getY_exec right (show a₂.reg 71=.ptr b.addr from rp)
  refine ⟨b₂.put 18 w,?_,rfl,rfl,by simp [Store.put,w],?_⟩
  · simp only [equalPoints,Script.exec,ax,bx,ay,by_,Option.bind_some]
    by_cases x : a.point.1=b.point.1 <;> by_cases y : a.point.2=b.point.2
    all_goals simp [Script.exec,b₂,a₂,b₁,a₁,Store.put,Comparison.target,assign,Atom.exec,Assignment.eval,
      Function.update,Prod.ext_iff,x,y,w,lp]
  · intro i off
    simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at off
    simp [b₂,a₂,b₁,a₁,Store.put,off.1,off.2.1,off.2.2.1,off.2.2.2.1,off.2.2.2.2]

def markPair : Code := .seq equalPoints <| .seq (checkGuard true false 7) <| .seq (checkGuard false true 8) <|
  .branch (.equal 18 5) .skip (putField 70 5 71)

theorem mark_exec (s : Mem) (v : SpliceView) {a b : Cell} {lo hi : Option Cell}
    (lp : s.reg 70=.ptr a.addr) (rp : s.reg 71=.ptr b.addr)
    (left : HasPayload s.heap a) (right : HasPayload s.heap b)
    (l : s.reg 7=word lo) (r : s.reg 8=word hi) (nil_ : s.reg 5=.nil)
    (lx : lo.map Cell.point=v.leftEnd) (rx : hi.map Cell.point=v.rightEnd)
    (prev : ∀ c∈lo,HasPayload s.heap c) (next : ∀ c∈hi,HasPayload s.heap c) :
    ∃ t,markPair.exec s=some t ∧
      t.heap=(if v.InEdit a.point.1 ∧ a.point=b.point then setField s.heap a.addr 5 (.ptr b.addr) else s.heap) ∧
      ∀ i : Reg,i∉[18,30,31,32,33] → t.reg i=s.reg i := by
  obtain ⟨u,eq,heap,col,flag,regs⟩ := equal_exec s lp rp left right
  obtain ⟨k,lcheck,kh,lf,keepL⟩ := checkGuard_column true false 7 lo a.point.1 ((regs _ (by decide)).trans l) col
    ((regs _ (by decide)).trans nil_) (heap ▸ prev)
  obtain ⟨z,rcheck,zh,rf,keepR⟩ := checkGuard_column false true 8 hi a.point.1
    ((keepL _ (by decide) (by decide)).trans ((regs _ (by decide)).trans r))
    ((keepL _ (by decide) (by decide)).trans col)
    ((keepL _ (by decide) (by decide)).trans ((regs _ (by decide)).trans nil_)) (kh ▸ heap ▸ next)
  have mem := zh.trans (kh.trans heap)
  have keep (i : Reg) (off : i∉[18,30,31,32,33]) : z.reg i=s.reg i := by
    have small : i≠18 ∧ i≠31 := by simp_all
    exact (keepR i small.1 small.2).trans ((keepL i small.1 small.2).trans (regs i off))
  have pair : z.reg 18=(if v.InEdit a.point.1 ∧ a.point=b.point then .ptr a.addr else .nil) := by
    rw [rf,lf,flag]
    simp only [SpliceView.InEdit,←lx,←rx]
    by_cases same : a.point=b.point <;> cases lo <;> cases hi <;> simp [same,ite_and]
    all_goals split_ifs <;> rfl
  have zero := (keep 5 (by decide)).trans nil_
  by_cases accept : v.InEdit a.point.1 ∧ a.point=b.point
  · have live : a.addr∈z.heap.keys := by
      obtain ⟨row,lk,_⟩ := fetch left.1
      exact mem ▸ Finmap.mem_of_lookup_eq_some lk
    have write := putField_exec (s:=z) (f:=5) (v:=71) ((keep 70 (by decide)).trans lp) live
    rw [ite_eq_left accept] at pair
    refine ⟨{z with heap:=setField z.heap a.addr 5 (z.reg 71)},?_,?_,keep⟩
    · simp only [markPair,Script.exec,eq,lcheck,rcheck,Option.bind_some,Comparison.target,pair,zero]
      simpa using write
    · rw [ite_eq_left accept,mem,(keep 71 (by decide)).trans rp]
  · rw [ite_eq_right accept] at pair
    exact ⟨z,by simp [markPair,Script.exec,eq,lcheck,rcheck,Comparison.target,pair,zero],by rwa [ite_eq_right accept],keep⟩

end DCH.Merger.Physical.SharedHandle.ContactPartners
