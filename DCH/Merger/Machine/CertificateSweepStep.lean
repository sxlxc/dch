module

public import DCH.Merger.Machine.CertificateProductionCall

/-! Generate the edges examined by the linear overlay from two physical
source threads. Each iteration records four source-shell addresses and
advances the edge whose right endpoint comes first. -/

@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.BridgeCode.CertificateDifference.Sweep
open PointerMachine FingerTree.Code SourceSplice SharedHandle Publish
open scoped Classical

def flag : Code := .branch (.equal 22 5) (set 37 0) (.branch (.equal 24 5) (set 37 0) (set 37 1))
def armed (a b : List Cell) : ℝ := if a.isEmpty ∨ b.isEmpty then 0 else 1

theorem flag_exec (s : Mem) (a b : List Cell) (x : s.reg 22=head a) (y : s.reg 24=head b) (nil_ : s.reg 5=.nil) :
    flag.exec s=some (s.put 37 (.scalar (armed a b))) := by
  cases a <;> cases b <;> simp [flag,armed,Script.exec,Comparison.target,x,y,nil_,head,set,assign,Atom.exec,Assignment.eval]

def loadEnd (cur dst : Reg) : Code := .seq (load cur 1 dst) (.branch (.equal dst 5) (assign (.copy cur dst)) .skip)

theorem loadEnd_exec {s : Mem} {c : Cell} {cs : List Cell} (cur dst : Reg) (different : cur≠dst) (safe : dst≠5)
    (source : Chain s.heap 1 (c::cs)) (at_ : s.reg cur=.ptr c.addr) (nil_ : s.reg 5=.nil) :
    (loadEnd cur dst).exec s=some (s.put dst (.ptr (cs.head?.getD c).addr)) := by
  obtain ⟨rec,lk,_,next,_,_⟩ := source
  have rd := read_exec (d:=dst) at_ (show read s.heap c.addr 1=some (head cs) by simp [FingerTree.Code.read,lk,next])
  cases cs <;> simp [loadEnd,Script.exec,rd,Comparison.target,head,Store.put,assign,Atom.exec,Assignment.eval,Ne.symm safe,
    different,at_,nil_,Function.update_idem]

def data (p : Proposal) (tail : Word) : Fin 9→Word :=
  Function.update (Function.update (Function.update (Function.update (Function.update
    (fun _ => .nil) 2 (.ptr p.a.addr)) 3 (.ptr p.b.addr)) 5 (.ptr p.c.addr)) 6 (.ptr p.d.addr)) 8 tail

def record : Code := ops [.write 28 2 22,.write 28 3 23,.write 28 5 24,.write 28 6 25,.write 28 8 26,.assignment (.copy 28 26)]
def make (s : Mem) (p : Proposal) : Mem := ⟨Function.update (Function.update s.reg 28 (.ptr p.row)) 26 (.ptr p.row),
  s.heap.insert p.row (data p (s.reg 26))⟩

theorem record_exec (s : Mem) (a b c d : Cell) (x : s.reg 22=.ptr a.addr) (y : s.reg 23=.ptr b.addr)
    (z : s.reg 24=.ptr c.addr) (w : s.reg 25=.ptr d.addr) :
    let p : Proposal := ⟨fresh s,a,b,c,d⟩
    record.exec (allocation s 28)=some (make s p) := by
  simp [record,make,data,allocation,ops,Script.exec,Atom.exec,Assignment.eval,Store.put,x,y,z,w]

theorem recorded (s : Mem) (p : Proposal) (unused : p.row∉s.heap.keys) (orig : ∀ i,HasPayload s.heap (p.cells i)) :
    let t := make s p
    p.Stored t.heap ∧ read t.heap p.row 8=some (s.reg 26) ∧ Allocated s.heap t.heap [p.row] := by
  have al : Allocated s.heap (make s p).heap [p.row] := .push .nil _ _ unused
  exact ⟨⟨by simp [make,data,FingerTree.Code.read],by simp [make,data,FingerTree.Code.read],by simp [make,data,FingerTree.Code.read],
    by simp [make,data,FingerTree.Code.read],fun i => payload_lift al (orig i)⟩,by simp [make,data,FingerTree.Code.read],al⟩

def advance : Code := .seq (getX 23 30) (.seq (getX 25 31) (.branch (.less 31 30) (load 24 1 24) (load 22 1 22)))
def step : Routine R F := .seq 5 ((.seq (loadEnd 22 23) (loadEnd 24 25) : Code).code 5)
  (.seq 5 (allocate 28) (.seq 5 (record.code 5) ((.seq advance flag : Code).code 5)))
def loop : Routine R F := .repeatWhile (.less 19 37) 5 step
def survey : Routine R F := .seq 5 (flag.code 5) loop

def lesser (c d : Cell) : Bool := decide (c.point.1≤d.point.1)

theorem advance_exec {s : Mem} {a c u v : Cell} (as cs : List Cell)
    (x : s.reg 22=.ptr a.addr) (y : s.reg 23=.ptr u.addr) (z : s.reg 24=.ptr c.addr) (w : s.reg 25=.ptr v.addr)
    (pa : HasPayload s.heap u) (pc : HasPayload s.heap v)
    (l : read s.heap a.addr 1=some (head as)) (r : read s.heap c.addr 1=some (head cs)) :
    ∃ t,advance.exec s=some t ∧ t.heap=s.heap ∧
      t.reg 22=head (if lesser u v then as else a::as) ∧ t.reg 24=head (if lesser u v then c::cs else cs) ∧
      ∀ k : Reg,k∉[22,24,30,31] → t.reg k=s.reg k := by
  let n := (s.put 30 (.ptr u.base)).put 30 (.scalar u.point.1)
  let m := (n.put 31 (.ptr v.base)).put 31 (.scalar v.point.1)
  have get : (getX 23 30).exec s=some n := getX_exec pa y
  have get' : (getX 25 31).exec n=some m := getX_exec (s:=n) pc w
  have keep (k : Reg) (h : k≠30) (g : k≠31) : m.reg k=s.reg k := by simp [m,n,Store.put,h,g]
  by_cases before : u.point.1≤v.point.1
  · have rd : (load 22 1 22 : Code).exec m=some (m.put 22 (head as)) := read_exec (s:=m) x l
    refine ⟨m.put 22 (head as),?_,rfl,by simp [lesser,before,Store.put],by simpa [lesser,before,Store.put,head,m,n] using z,?_⟩
    · have cmp : (Comparison.less 31 30).target m=some false := by simp [Comparison.target,m,n,Store.put,not_lt_of_ge before]
      simpa only [advance,Script.exec,get,Option.bind_some,get',cmp,Bool.false_eq_true,ite_false] using rd
    · intro k no
      simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at no
      exact (Function.update_of_ne no.1 ..).trans (keep k no.2.2.1 no.2.2.2)
  · have rd : (load 24 1 24 : Code).exec m=some (m.put 24 (head cs)) := read_exec (s:=m) z r
    refine ⟨m.put 24 (head cs),?_,rfl,by simpa [lesser,before,Store.put,head,m,n] using x,by simp [lesser,before,Store.put],?_⟩
    · have cmp : (Comparison.less 31 30).target m=some true := by simp [Comparison.target,m,n,Store.put,lt_of_not_ge before]
      simpa only [advance,Script.exec,get,Option.bind_some,get',cmp,ite_true] using rd
    · intro k no
      simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at no
      exact (Function.update_of_ne no.2.1 ..).trans (keep k no.2.2.1 no.2.2.2)

end DCH.Merger.Physical.BridgeCode.CertificateDifference.Sweep
