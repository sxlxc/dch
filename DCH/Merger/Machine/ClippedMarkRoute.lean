module

public import DCH.Merger.Machine.ClippedMarkWrite
import Mathlib.Tactic

/-! Follow an edited source shell to its durable marked occurrence.
The caller payload supplies the unmodified numerical coordinates.
The three shortcut handles remain resident across the packet scan. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace.ClippedLookup
open PointerMachine FingerTree.Code BridgeCode SourceSplice Overlay SpliceView SharedHandle
open scoped Classical

structure AttachedMark (h : Storage) (side : Bool) (pub : ℕ) (v : MarkedVertex) (addr : Shortcut→ℕ) where
  room : ℕ
  book : ℕ
  record : ℕ
  root : read h pub 7=some (.ptr room)
  ptr : read h room 8=some (.ptr book)
  mark : read h book (sourceField side)=some (.ptr record)
  column : read h record 0=some (.scalar v.p.1)
  owner : read h record 1=some (name (v.owner.map addr))
  direct : v.owner=none → ∃j,read h record 2=some (.ptr j)

/-- A source shell in the spliced thread, with its durable public occurrence. -/
structure EdgeEnd (h : Storage) (side : Bool) (c : Cell) (m : MarkedVertex) (addr : Shortcut → ℕ) where
  point : c.point=m.p
  payload : HasPayload h c
  publicId : ℕ
  handle : read h c.addr 2=some (.ptr publicId)
  attached : AttachedMark h side publicId m addr

structure Occurrence where
  shell : Cell
  handle : ℕ
  room : ℕ
  book : ℕ
  record : ℕ
  vertex : ℕ

def Occurrence.reads (q : Occurrence) := [q.shell.addr,q.shell.base,q.handle,q.room,q.book]
def rowWord (xs : List Occurrence) (stop : Word) := (xs.head?.map (fun q => Word.ptr q.shell.addr)).getD stop

structure Occurrence.Stored (q : Occurrence) (d : Bool) (h : Storage) (next : Word) : Prop where
  base : read h q.shell.addr 0=some (.ptr q.shell.base)
  x : read h q.shell.base 0=some (.scalar q.shell.point.1)
  y : read h q.shell.base 1=some (.scalar q.shell.point.2)
  handle : read h q.shell.addr 2=some (.ptr q.handle)
  room : read h q.handle 7=some (.ptr q.room)
  book : read h q.room 8=some (.ptr q.book)
  offset : read h q.book (sourceField d)=some (.ptr q.record)
  next : read h q.shell.addr 1=some next
  record : q.record∈h.keys

theorem Occurrence.Stored.copy {q d h k next} (old : Occurrence.Stored q d h next)
    (frame : ∀i∈q.reads,∀f,read k i f=read h i f) (keys : k.keys=h.keys) : q.Stored d k next := by
  refine ⟨(frame _ (by simp [reads]) _).trans old.base,(frame _ (by simp [reads]) _).trans old.x,
    (frame _ (by simp [reads]) _).trans old.y,(frame _ (by simp [reads]) _).trans old.handle,
    (frame _ (by simp [reads]) _).trans old.room,(frame _ (by simp [reads]) _).trans old.book,
    (frame _ (by simp [reads]) _).trans old.offset,(frame _ (by simp [reads]) _).trans old.next,keys ▸ old.record⟩

def readOccurrence (d : Bool) : Code :=
  .seq (load 157 0 156) <| .seq (load 156 0 164) <| .seq (load 156 1 165) <|
  .seq (load 157 2 156) <| .seq (load 156 7 156) <| .seq (load 156 8 156) <|
  .seq (load 156 (sourceField d) 163) (load 157 1 157)

def scratch : List Reg := [156,157,163,164,165,166,167,168,169]
def paintOccurrence (d : Bool) : Routine R F := .seq 5 ((readOccurrence d).code 5) (paintMark.code 5)

theorem read_occurrence (s : Mem) (d : Bool) (q : Occurrence) (next : Word) (old : q.Stored d s.heap next)
    (current : s.reg 157=.ptr q.shell.addr) :
    ∃ t,(readOccurrence d).exec s=some t ∧ t.heap=s.heap ∧ t.reg 157=next ∧ t.reg 163=.ptr q.record ∧
      t.reg 164=.scalar q.shell.point.1 ∧ t.reg 165=.scalar q.shell.point.2 ∧
      ∀i : Reg,i∉scratch → t.reg i=s.reg i := by
  let a := s.put 156 (.ptr q.shell.base)
  let b := a.put 164 (.scalar q.shell.point.1)
  let c := b.put 165 (.scalar q.shell.point.2)
  let e := c.put 156 (.ptr q.handle)
  let f := e.put 156 (.ptr q.room)
  let g := f.put 156 (.ptr q.book)
  let i := g.put 163 (.ptr q.record)
  let t := i.put 157 next
  have r₁ : (load 157 0 156 : Code).exec s=some a := read_exec current old.base
  have r₂ : (load 156 0 164 : Code).exec a=some b := read_exec rfl old.x
  have r₃ : (load 156 1 165 : Code).exec b=some c := read_exec rfl old.y
  have r₄ : (load 157 2 156 : Code).exec c=some e := read_exec current old.handle
  have r₅ : (load 156 7 156 : Code).exec e=some f := read_exec rfl old.room
  have r₆ : (load 156 8 156 : Code).exec f=some g := read_exec rfl old.book
  have r₇ : (load 156 (sourceField d) 163 : Code).exec g=some i := read_exec rfl old.offset
  have r₈ : (load 157 1 157 : Code).exec i=some t := read_exec current old.next
  refine ⟨t,by simp only [readOccurrence,Script.exec,r₁,Option.bind_some,r₂,r₃,r₄,r₅,r₆,r₇,r₈],rfl,rfl,rfl,rfl,rfl,?_⟩
  intro j hj
  simp only [scratch,List.mem_cons,List.not_mem_nil,or_false,not_or] at hj
  simp [t,i,g,f,e,c,b,a,Store.put,hj]

def ready {v : SpliceView} (s : Mem) (opts : AnchorOwners v) (addr : Shortcut→ℕ) :=
  s.reg 160=name (opts.left.map addr) ∧ s.reg 161=name (opts.center.map addr) ∧ s.reg 162=name (opts.right.map addr) ∧ s.reg 5=.nil

theorem paint_occurrence (s : Mem) {v : SpliceView} (opts : AnchorOwners v) (addr : Shortcut→ℕ)
    (d : Bool) (q : Occurrence) (next : Word) (old : q.Stored d s.heap next)
    (eqs : ∀k∈opts.candidates,Equation s.heap addr k) (cur : s.reg 157=.ptr q.shell.addr) (ports : ready s opts addr) :
    let p := q.shell.point
    let w := name ((opts.mark p).owner.map addr)
    ∃ t,(paintOccurrence d).Runs s t ((readOccurrence d).cost+1+paintMark.cost) s.size ∧
      t.heap=painted s.heap q.record p w ∧ t.reg 157=next ∧ read t.heap q.record 0=some (.scalar p.1) ∧ read t.heap q.record 1=some w ∧
      t.heap.keys=s.heap.keys ∧ (∀j f,j≠q.record ∨ f≠0 ∧ f≠1 → read t.heap j f=read s.heap j f) ∧ ∀j : Reg,j∉scratch → t.reg j=s.reg j := by
  obtain ⟨a,read_,heap,step,rec,x,y,frame⟩ := read_occurrence s d q next old cur
  obtain ⟨t,run,changed,col,owner,keys,keep,regs⟩ := paint_runs a opts q.shell.point addr (heap ▸ eqs) q.record rec (heap ▸ old.record)
    ((frame 160 (by decide)).trans ports.1) ((frame 161 (by decide)).trans ports.2.1) ((frame 162 (by decide)).trans ports.2.2.1)
    x y ((frame 5 (by decide)).trans ports.2.2.2)
  have full := Routine.seq_runs 5 ((readOccurrence d).sound 5 read_).1 run
  have sz : a.size=s.size := congrArg Finset.card (congrArg Finmap.keys heap)
  refine ⟨t,full.mono le_rfl (by simp [sz]),changed.trans (congrArg (fun h => painted h _ _ _) heap),(regs _ (by decide)).trans step,col,owner,
    keys.trans (congrArg Finmap.keys heap),fun j f m => (keep j f m).trans (congrArg (fun h => read h j f) heap),?_⟩
  intro j outside
  apply (regs j _).trans (frame j outside)
  intro bad;exact outside (by simp only [scratch,List.mem_cons,List.not_mem_nil,or_false] at bad ⊢;tauto)

end DCH.Merger.Physical.PaperReplace.ClippedLookup
