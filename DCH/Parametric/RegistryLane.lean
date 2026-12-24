module

public import DCH.Parametric.IncidenceDirectory
import Mathlib.Tactic

/-! Dispatch a physical membership change through the selected descriptor
ports. Its time is independent of every bucket's population. -/
@[expose] public section
noncomputable section
namespace DCH.IntervalTree.Registry.Native
open PointerMachine HeapFrame Incidence Merger.Physical.BridgeCode
open scoped Classical
abbrev Mem := Store 14 6
abbrev Code := Script 14 6

def fetch (k : Lane) : Code := .seq (.atom (.read 10 k.slot 0))
  (.branch (.equal 11 13) (assign (.clear 1)) (.atom (.read 11 k.slot 1)))
def fetched (s : Mem) (c : Directory) (k : Lane) (i : ℕ) (dest : Option ℕ) :=
  (s.put 0 (.ptr (c.link k (.line i)))).put 1 (Incidence.Native.ownerWord (c.sites k) dest)

theorem fetch_exec {s : Mem} {c e state i} (at_ : At c e s.heap state) (k : Lane) (line : Ref.line i∈c.nodes.live)
    (dest : Option ℕ) (room : Room c dest) (ptr : s.reg 10=.ptr (c.nodes.address (.line i)))
    (target : s.reg 11=page c dest) (zero : s.reg 13=.nil) :
    (fetch k).exec s=some (fetched s c k i dest) := by
  obtain ⟨row,rd,ports⟩ := at_.descriptors _ line
  cases dest with
  | none => simp [fetch,fetched,assign,Script.exec,Atom.exec,Assignment.eval,Comparison.target,Store.put,ptr,rd,ports,target,zero,page,Incidence.Native.ownerWord]
  | some u =>
    obtain ⟨hdr,lk,slot⟩ := at_.descriptors _ (room u rfl)
    simp [fetch,fetched,assign,Script.exec,Atom.exec,Assignment.eval,Comparison.target,Store.put,ptr,rd,ports,target,zero,page,Incidence.Native.ownerWord,lk,slot]
    rfl

def call (k : Lane) : Routine 14 6 := .seq 13 ((fetch k).code 13) (Incidence.Native.program.bank 4)

theorem call_runs {s : Mem} {c e state i} (old : At c e s.heap state) (k : Lane)
    (line : Ref.line i∈c.nodes.live) (dest : Option ℕ) (room : Room c dest)
    (ptr : s.reg 10=.ptr (c.nodes.address (.line i))) (target : s.reg 11=page c dest) (zero : s.reg 13=.nil) :
    ∃ t,(call k).Runs s t 53 s.size ∧ At c e t.heap (k.put state (retarget (k.get state) i dest).ret) ∧
      Incidence.Native.Framed (c.sites k) s.heap t.heap ∧ ∀j : Fin 14,10≤j.val → t.reg j=s.reg j := by
  let b := fetched s c k i dest
  obtain ⟨book,rep,scope⟩ := old.books k
  obtain ⟨u,run,fields,frame,_⟩ := Incidence.Native.move_runs (s:=b.base (K:=4)) (old.lanes k) rep scope line dest room rfl rfl
  let t := u.extend (b.extra (K:=4))
  have lift := Incidence.Native.program.bank_runs (b.extra (K:=4)) run
  rw [Store.extend_base] at lift
  have all_ := Routine.seq_runs 13 ((fetch k).sound 13 (fetch_exec old k line dest room ptr target zero)).1 lift
  have result := retarget_ok rep i dest
  have supported := (scope.remove i ((k.get state).owner i)).add line dest room
  refine ⟨t,all_.mono (by change 4+1+48≤53;decide) (max_self _).le,old.replace fields ⟨_,result.1,supported⟩ frame,frame,?_⟩
  intro j hj
  have high (i : Fin 4) : t.reg (Fin.natAdd 10 i)=b.reg (Fin.natAdd 10 i) := by simp [t,Store.extend,Store.extra]
  obtain ⟨i,eq⟩ : ∃ i : Fin 4,j=Fin.natAdd 10 i := ⟨⟨j.val-10,by omega⟩,Fin.ext (by simp;omega)⟩
  subst j;rw [high];fin_cases i <;> rfl

end DCH.IntervalTree.Registry.Native
