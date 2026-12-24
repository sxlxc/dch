module

public import DCH.Merger.Machine.LostEqualityOccurrence

/-! Copy a homogeneous crossing into a temporary comparison row while
retaining its public address. Negating the numerator lets a left-to-right
site scan prepend rows in the order required by the difference walk. -/

@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace.EqualityIndex
open Historical PointerMachine FingerTree.Code SourceSplice SharedHandle BridgeCode Publish
open BridgeCode.CertificateDifference (Column)
open scoped Classical

structure ComparisonRow where
  addr : ℕ
  publicId : ℕ
  column : ℝ

def ComparisonRow.key (r : ComparisonRow) : CertificateDifference.Row := (r.addr,-r.column)
def comparisonHead (xs : List ComparisonRow) : Word := name (xs.head?.map ComparisonRow.addr)
def ComparisonRows (h : Storage) : List ComparisonRow → Prop
  | [] => True
  | r::rs => Column h r.key ∧ read h r.addr 1=some (comparisonHead rs) ∧
    read h r.addr 2=some (.ptr r.publicId) ∧ Column h (r.publicId,r.column) ∧ ComparisonRows h rs

theorem ComparisonRows.allocated {base h : Storage} {as_} (al : Allocated base h as_) {xs} (r : ComparisonRows base xs) :
    ComparisonRows h xs := by
  induction xs with
  | nil => trivial
  | cons v vs ih =>
    obtain ⟨⟨d,pos,n,den⟩,next,id,⟨d',pos',n',den'⟩,tail⟩ := r
    exact ⟨⟨d,pos,allocated_read al n,allocated_read al den⟩,allocated_read al next,allocated_read al id,⟨d',pos',allocated_read al n',allocated_read al den'⟩,ih tail⟩

theorem ComparisonRows.stream {h : Storage} {xs} (rows : ComparisonRows h xs) :
    CertificateDifference.Stream h (xs.map ComparisonRow.key) := by
  induction xs with
  | nil => trivial
  | cons v vs ih =>
    exact ⟨rows.1,(show comparisonHead vs=Incidence.head (vs.map ComparisonRow.key) by cases vs <;> rfl) ▸ rows.2.1,
      ih rows.2.2.2.2⟩

def readColumn : Code := .seq (load 83 0 85) (load 83 7 86)
def copyFields : Code := ops [.assignment (.arithmetic .sub 19 85 85),.write 84 0 85,.write 84 7 86,
  .write 84 2 83,.write 84 1 82,.assignment (.copy 84 82)]
def copyColumn : Routine R F := .seq 5 (readColumn.code 5) (.seq 5 (allocate 84) (copyFields.code 5))

def comparisonData (num den head ref : Word) : Fin 9→Word :=
  Function.update (Function.update (Function.update (Function.update (fun _ => .nil) 0 num) 7 den) 2 ref) 1 head

theorem copy_column (s : Mem) (row : EndRow) (old : Column s.heap (row.addr,row.column))
    (xs : List ComparisonRow) (prior : ComparisonRows s.heap xs) (head_ : s.reg 82=comparisonHead xs)
    (read_ : s.reg 83=.ptr row.addr) (zero : s.reg 19=.scalar 0) :
    ∃ (t : Mem) (new_ : ComparisonRow),copyColumn.Runs s t (readColumn.cost+2+copyFields.cost+1) (s.size+1) ∧
      new_.publicId=row.addr ∧ new_.column=row.column ∧ ComparisonRows t.heap (new_::xs) ∧
      Allocated s.heap t.heap [new_.addr] ∧ t.reg 82=comparisonHead (new_::xs) ∧
      (∀j : Reg,j∉[82,84,85,86] → t.reg j=s.reg j) := by
  obtain ⟨d,pos,n,den⟩ := old
  let a := s.put 85 (.scalar (row.column*d))
  let b := a.put 86 (.scalar d)
  have r := read_exec (d:=85) read_ n
  have r' := read_exec (s:=a) (b:=83) (d:=86) read_ den
  have reads : readColumn.exec s=some b := by
    simp only [readColumn,Script.exec,show (load 83 0 85 : Code).exec s=some a from r,Option.bind_some]
    exact r'
  let i := fresh b
  let new_ : ComparisonRow := ⟨i,row.addr,row.column⟩
  let c := allocation b 84
  let t : Mem := ⟨Function.update (Function.update c.reg 85 (.scalar (-(row.column*d)))) 82 (.ptr i),
     s.heap.insert i (comparisonData (.scalar (-(row.column*d))) (.scalar d) (comparisonHead xs) (.ptr row.addr))⟩
  have copied : copyFields.exec c=some t := by
    simp [copyFields,ops,Script.exec,Atom.exec,Assignment.eval,c,allocation,t,i,b,a,Store.put,comparisonData,zero,head_,read_,Arithmetic.eval]
  have al : Allocated s.heap t.heap [i] := .push .nil _ _ (fresh_unused b)
  have bill := Routine.seq_runs 5 (readColumn.sound 5 reads).1 (Routine.seq_runs 5 (allocate_runs b 84) (copyFields.sound 5 copied).1)
  have sz : c.size=s.size+1 := by
    change (b.heap.insert i _).keys.card=s.heap.keys.card+1
    rw [insertKeys,Finset.card_insert_of_notMem (fresh_unused b)]
    rfl
  refine ⟨t,new_,bill.mono (by omega) (by change max s.size (max (s.size+1) c.size)≤_;rw [sz];omega),rfl,rfl,
    ⟨⟨d,pos,?_,?_⟩,?_,?_,⟨d,pos,allocated_read al n,allocated_read al den⟩,prior.allocated al⟩,al,rfl,?_⟩
  · simp [t,new_,ComparisonRow.key,FingerTree.Code.read,comparisonData]
  · simp [t,new_,ComparisonRow.key,FingerTree.Code.read,comparisonData]
  · simp [t,new_,FingerTree.Code.read,comparisonData]
  · simp [t,new_,FingerTree.Code.read,comparisonData]
  · intro j ne
    simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at ne
    simp [t,c,allocation,b,a,Store.put,ne]

end DCH.Merger.Physical.PaperReplace.EqualityIndex
