module

public import DCH.Merger.LostEqualitySlots
public import DCH.Merger.Machine.BridgeRemove
public import DCH.Merger.Machine.CertificateColumnsHeap
public import DCH.Merger.Machine.ReplaceCreate

/-! Materialize or clear one of the two line-16 incidences of a reversed
streak. The certificate row contains its facing source-edge shells; a
virtual end has null shells. Comparisons use the opposite end's positive
homogeneous column. The source and its public handle lead to the stable
descriptor room in two pointer reads. -/

@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace.EqualityIndex
open PointerMachine FingerTree.Code SourceSplice BridgeCode
open BridgeCode.CertificateDifference (Column)
open scoped Classical

/-- The first four fields of the room belong to the bridge descriptors. -/
def field (side right : Bool) : Fin 9 :=
  if side then (if right then 7 else 6) else (if right then 5 else 4)

def shellField (right : Bool) : Fin 9 := if right then 6 else 5

structure EndRow where
  addr : ℕ
  column : ℝ
  edge : Option (Cell × Cell)

def EndRow.inside (e : EndRow) (right : Bool) := e.edge.map (fun ab => if right then ab.2 else ab.1)
def EndRow.outside (e : EndRow) (right : Bool) := e.edge.map (fun ab => if right then ab.1 else ab.2)

structure EndRow.Stored (e : EndRow) (h : Storage) : Prop where
  column : Column h (e.addr,e.column)
  shells : ∀ dir, read h e.addr (shellField dir)=some (word (e.inside dir))

def accepted (right : Bool) (x limit : ℝ) : Prop := if right then x<limit else limit<x

def destination (right : Bool) (e other : EndRow) : Option Cell := do
  let z ← e.inside right
  if accepted right z.point.1 other.column then e.outside right else none

def paint (h : Storage) (room : Point→ℕ) (side right : Bool) (e other : EndRow) (w : Word) :=
  match destination right e other with
  | none => h
  | some z => setField h (room z.point) (field side right) w

def install (side right : Bool) (value : Reg) : Code :=
  .seq (load 42 (shellField (!right)) 45) (.seq (load 45 2 45)
    (.seq (load 45 7 45) (putField 45 (field side right) value)))

def compareEnd (right : Bool) : Comparison R := if right then .less 46 47 else .less 47 46

/-- Registers 42 and 43 hold the two boundary rows. Pass register 42
as the value when installing, or the null register 44 when retiring. -/
def update (side right : Bool) (value : Reg) : Code :=
  .seq (load 42 (shellField right) 45) <|
    .branch (.equal 45 44) .skip <|
      .seq (load 45 0 45) <| .seq (load 45 0 46) <| .seq (load 43 7 48) <|
        .seq (assign (.arithmetic .mul 46 48 46)) <| .seq (load 43 0 47) <|
          .branch (compareEnd right) (install side right value) .skip

structure Routing (h : Storage) (loc room : Point→ℕ) (q : Cell) : Prop where
  payload : HasPayload h q
  backlink : read h q.addr 2=some (.ptr (loc q.point))
  target : read h (loc q.point) 7=some (.ptr (room q.point))
  live : room q.point∈h.keys

private theorem outside_shell (e : EndRow) (right : Bool) : e.inside (!right)=e.outside right := by
  cases right <;> rfl

private theorem install_exec (s : Mem) (side right : Bool) (value : Reg) (e : EndRow) {z}
    (stored : e.Stored s.heap) (atEnd : s.reg 42=.ptr e.addr) (oc : e.outside right=some z)
    {loc room} (path : Routing s.heap loc room z) (safe : value ≠ 45) :
    ∃ t,(install side right value).exec s=some t ∧
      t.heap=setField s.heap (room z.point) (field side right) (s.reg value) ∧
      ∀ i, i≠45 → t.reg i=s.reg i := by
  have link := stored.shells (!right)
  rw [outside_shell,oc] at link
  let a := s.put 45 (.ptr z.addr)
  let b := a.put 45 (.ptr (loc z.point))
  let c := b.put 45 (.ptr (room z.point))
  have first : (load 42 (shellField (!right)) 45 : Code).exec s=some a := read_exec atEnd link
  have second : (load 45 2 45 : Code).exec a=some b := read_exec rfl path.backlink
  have third : (load 45 7 45 : Code).exec b=some c := read_exec rfl path.target
  have val : c.reg value=s.reg value := by simp [a,b,c,Store.put,safe]
  have step := putField_exec (s:=c) (b:=45) (f:=field side right) (v:=value)
    (show c.reg 45=.ptr (room z.point) from rfl) path.live
  refine ⟨{c with heap := setField c.heap (room z.point) (field side right) (c.reg value)},
    by simp only [install,Script.exec,first,Option.bind_some,second,third,step],?_,?_⟩
  · change setField s.heap _ _ (c.reg value) = _
    rw [val]
  · intro i hi;simp [a,b,c,Store.put,hi]

theorem update_exec (s : Mem) (side right : Bool) (value : Reg) (e other : EndRow)
    (src : e.Stored s.heap) (limit : Column s.heap (other.addr,other.column))
    (ptrE : s.reg 42=.ptr e.addr) (ptrF : s.reg 43=.ptr other.addr) (nul : s.reg 44=.nil)
    {loc room} (paths : ∀ ab∈e.edge,Routing s.heap loc room ab.1 ∧ Routing s.heap loc room ab.2)
    (safe : value∉([45,46,47,48] : List Reg)) :
    ∃ t, ((update side right value).code 5).Runs s t 22 s.size ∧
      t.heap=paint s.heap room side right e other (s.reg value) ∧
      ∀ i, i∉([45,46,47,48] : List Reg) → t.reg i=s.reg i := by
  have leg := src.shells right
  cases link : e.edge with
  | none =>
    have inside : e.inside right=none := by simp [EndRow.inside,link]
    rw [inside] at leg
    let t := s.put 45 .nil
    have get : (load 42 (shellField right) 45 : Code).exec s=some t := read_exec ptrE leg
    have exec : (update side right value).exec s=some t := by simp [update,Script.exec,get,t,Comparison.target,Store.put,nul]
    refine ⟨t,((update side right value).sound 5 exec).1.mono ?_ le_rfl,?_,?_⟩
    · norm_num [update,install,load,assign,putField,Script.cost]
    · simp [paint,destination,inside,t,Store.put]
    · intro i no;simp at no;simp [t,Store.put,no.1]
  | some ab =>
    let z := if right then ab.2 else ab.1
    let p := if right then ab.1 else ab.2
    have inside : e.inside right=some z := by simp [z,EndRow.inside,link]
    have outside : e.outside right=some p := by simp [p,EndRow.outside,link]
    have route := paths ab link
    have data : HasPayload s.heap z := by cases right <;> first | exact route.1.payload | exact route.2.payload
    have pr : Routing s.heap loc room p := by cases right <;> first | exact route.1 | exact route.2
    obtain ⟨row,live,x,_⟩ := data.2
    obtain ⟨den,pos,num,denom⟩ := limit
    rw [inside] at leg
    let a := s.put 45 (.ptr z.addr)
    let b := a.put 45 (.ptr z.base)
    let c := b.put 46 (.scalar z.point.1)
    let u := c.put 48 (.scalar den)
    let v := u.put 46 (.scalar (z.point.1*den))
    let t := v.put 47 (.scalar (other.column*den))
    have one : (load 42 (shellField right) 45 : Code).exec s=some a := read_exec ptrE leg
    have two : (load 45 0 45 : Code).exec a=some b := read_exec rfl data.1
    have three : (load 45 0 46 : Code).exec b=some c :=
      read_exec rfl (show read s.heap z.base 0=some (.scalar z.point.1) by simp [FingerTree.Code.read,live,x])
    have four : (load 43 7 48 : Code).exec c=some u := read_exec ptrF denom
    have five : (assign (.arithmetic .mul 46 48 46) : Code).exec u=some v := by
      simp [assign,Script.exec,Atom.exec,Assignment.eval,Arithmetic.eval,v,u,c,Store.put]
    have six : (load 43 0 47 : Code).exec v=some t := read_exec ptrF num
    have keep (i : Reg) (no : i∉([45,46,47,48] : List Reg)) : t.reg i=s.reg i := by
      simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at no
      simp [t,v,u,c,b,a,Store.put,no.1,no.2.1,no.2.2.1,no.2.2.2]
    have test : (compareEnd right).target t=some (decide (accepted right z.point.1 other.column)) := by
      cases right <;> simp [compareEnd,Comparison.target,accepted,t,v,Store.put,mul_lt_mul_iff_left₀ pos]
    have testNull : (Comparison.equal 45 44).target a=some false := by simp [a,Comparison.target,Store.put,nul]
    have pre : (update side right value).exec s =
        (if accepted right z.point.1 other.column then (install side right value).exec t else some t) := by
      simp only [update,Script.exec,one,testNull,Option.bind_some,Bool.false_eq_true,↓reduceIte,two,three,four,five,six,test]
      split <;> simp_all
    have bound : (update side right value).cost≤22 := by norm_num [update,install,load,assign,putField,Script.cost]
    by_cases lt : accepted right z.point.1 other.column
    · have yes := install_exec t side right value e src ptrE outside pr (fun eq => safe (by simp [eq]))
      obtain ⟨out,exec,heap,held⟩ := yes
      refine ⟨out,((update side right value).sound 5 (by simpa [pre,lt] using exec)).1.mono bound le_rfl,?_,?_⟩
      · rw [heap];simp [paint,destination,inside,outside,lt,keep value safe];rfl
      · intro i no;exact (held i (fun eq => no (by simp [eq]))).trans (keep i no)
    · refine ⟨t,((update side right value).sound 5 (by simp [pre,lt])).1.mono bound le_rfl,?_,keep⟩
      simp [paint,destination,inside,lt,t,v,u,c,b,a,Store.put]

end DCH.Merger.Physical.PaperReplace.EqualityIndex
