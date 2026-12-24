module

public import DCH.Merger.Machine.BridgeClassifier
public import DCH.Merger.Machine.PublicSplice
public import DCH.Merger.Machine.SplicePayload

/-! Read candidate and neighboring vertex coordinates through their stable
original-point shells. Only thirteen scalar slots and one temporary base
pointer are updated by the sampling pass. -/

@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.BridgeCode
open PointerMachine SourceSplice FingerTree.Code
open scoped Classical

def nodeReg (i : Fin 6) : Reg := ⟨10+i.val,by change 10+i.val<192;omega⟩
def nodeOf (i : Fin 13) (h : i.val<12) : Fin 6 := ⟨i.val/2,by omega⟩

def component (i : Fin 13) : Fin 9 := if i.val%2=0 then 0 else 1

def pull (i : Fin 13) : Code :=
  if h : i.val<12 then ops [.read (nodeReg (nodeOf i h)) 0 54,.read 54 (component i) (valueReg i)]
  else assign (.copy 4 (valueReg i))

def sampleVal (cells : Fin 6→Cell) (z : ℝ) (i : Fin 13) : ℝ :=
  if h : i.val<12 then
    let p := (cells (nodeOf i h)).point
    if i.val%2=0 then p.1 else p.2
  else 2*z

def Cursors (cells : Fin 6→Cell) (z : ℝ) (s : Mem) :=
  s.reg 4=.scalar (2*z) ∧ ∀ i,s.reg (nodeReg i)=.ptr (cells i).addr

theorem pull_result (cells : Fin 6→Cell) (z : ℝ) (s : Mem) (orig : ∀ i,HasPayload s.heap (cells i))
    (at_ : Cursors cells z s) (i : Fin 13) :
    ∃ t,(pull i).exec s=some t ∧ t.heap=s.heap ∧ t.reg (valueReg i)=.scalar (sampleVal cells z i) ∧
      ∀ k : Reg,k≠54→k≠valueReg i →t.reg k=s.reg k := by
  by_cases hi : i.val<12
  · let u := nodeOf i hi
    let c := cells u
    obtain ⟨shell,base⟩ := orig u
    obtain ⟨row,live,ref⟩ := fetch shell
    obtain ⟨coords,read,x,y⟩ := base
    have cur := at_.2 u
    let w := s.put 54 (.ptr c.base)
    let t := w.put (valueReg i) (coords (component i))
    have get : (.read (nodeReg u) 0 54 : Atom R F).exec s=some w := by simp [Atom.exec,cur,live,ref,w,c]
    have coordsAt : w.reg 54=.ptr c.base := by simp [w,Store.put]
    have read_ : (.read 54 (component i) (valueReg i) : Atom R F).exec w=some t := by have mem : w.heap=s.heap := rfl;simp [Atom.exec,coordsAt,mem,read,t,c]
    refine ⟨t,by rw [pull,dite_eq_left hi];change (Atom.exec (.read (nodeReg u) 0 54) s).bind _=_;rw [get];change (Atom.exec (.read 54 (component i) (valueReg i)) w).bind _=_;rw [read_];rfl,rfl,?_,?_⟩
    · have own : t.reg (valueReg i)=coords (component i) := by simp [t,Store.put]
      rw [own];simp only [sampleVal,dite_eq_left hi,component];split <;> assumption
    · exact fun k ne no => (Function.update_of_ne no ..).trans (Function.update_of_ne ne ..)
  · let t := s.put (valueReg i) (.scalar (2*z))
    refine ⟨t,by simp [pull,hi,assign,Script.exec,Atom.exec,Assignment.eval,t,at_.1],rfl,?_,
      fun _ _ ne => Function.update_of_ne ne ..⟩
    simp [t,Store.put,sampleVal,hi]

def pullAll : List (Fin 13)→Code
  | [] => .skip
  | i::is => .seq (pull i) (pullAll is)

theorem pull_all (cells : Fin 6→Cell) (z : ℝ) (s : Mem) (orig : ∀ i,HasPayload s.heap (cells i))
    (at_ : Cursors cells z s) (xs : List (Fin 13)) :
    ∃ t,(pullAll xs).exec s=some t ∧ t.heap=s.heap ∧ (∀ k : Reg,k.val<40 →t.reg k=s.reg k) ∧
      ∀ i,t.reg (valueReg i)=if i∈xs then .scalar (sampleVal cells z i) else s.reg (valueReg i) := by
  induction xs generalizing s with
  | nil => exact ⟨s,rfl,rfl,fun _ _ => rfl,fun _ => by simp⟩
  | cons i xs ih =>
    obtain ⟨a,first,heap,value,other⟩ := pull_result cells z s orig at_ i
    have low (k : Reg) (hk : k.val<40) : a.reg k=s.reg k := other k
      (fun eq => by subst k;contradiction) (fun eq => by subst k;change 40+i.val<40 at hk;omega)
    have src : Cursors cells z a := ⟨(low 4 (by decide)).trans at_.1,fun t => (low _ (by change 10+t.val<40;omega)).trans (at_.2 t)⟩
    obtain ⟨t,tail,final_,frame,reads⟩ := ih a (heap ▸ orig) src
    refine ⟨t,by simp only [pullAll,Script.exec,first,Option.bind_some,tail],final_.trans heap,
      fun k m => (frame k m).trans (low k m),?_⟩
    intro x;rw [reads]
    by_cases has : x∈xs
    · simp [has]
    · by_cases eq : x=i
      · subst x;simp [has,value]
      · have ne : valueReg x≠valueReg i := fun h => eq (Fin.ext (by have := congrArg Fin.val h;change 40+x.val=40+i.val at this;omega))
        have old := other _ (fun h => by have e := congrArg Fin.val h;change 40+x.val=54 at e;omega) ne
        simp [has,eq,old]

def sample := pullAll (List.finRange 13)

theorem sample_all (cells : Fin 6→Cell) (z : ℝ) (s : Mem) (orig : ∀ i,HasPayload s.heap (cells i))
    (at_ : Cursors cells z s) :
    ∃ t,sample.exec s=some t ∧ t.heap=s.heap ∧ (∀ k : Reg,k.val<40 →t.reg k=s.reg k) ∧ Typed t (sampleVal cells z) := by
  obtain ⟨t,run,h,low,all_⟩ := pull_all cells z s orig at_ (List.finRange 13)
  exact ⟨t,run,h,low,fun i => by simpa using all_ i⟩

structure Position where
  point : Cell
  prev : Option Cell
  next : Option Cell

def Position.model (p : Position) : Neighbors := ⟨p.prev.map Cell.point,p.point.point,p.next.map Cell.point⟩
def neighbors (a b : Position) : Fin 6→Cell := ![a.point,b.point,a.prev.getD a.point,a.next.getD a.point,b.prev.getD b.point,b.next.getD b.point]

theorem values_eq (a b : Position) (z : ℝ) : sampleVal (neighbors a b) z=values a.model b.model z := by
  funext i
  cases a with | mk p l r =>
    cases b with | mk q v w =>
      fin_cases i <;> simp [sampleVal,neighbors,Position.model,values,nodeOf]

end DCH.Merger.Physical.BridgeCode
