module

public import DCH.Merger.Machine.BridgeDirectoryOffer

/-! Capture one side of an old incident bridge from its archived source
record. The target for a deleted contact is read from the original source
thread at the pivot. Empty bridge slots skip all dereferences. -/

@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.BridgeCode
open PointerMachine FingerTree.Code SourceSplice
open Publish (Allocated)
open scoped Classical

namespace Capture
structure Record where
  row : ℕ
  edited : Cell
  fixed : Cell
  contact : Cell

structure Record.Stored (h : Storage) (r : Record) : Prop where
  edit : read h r.row 0=some (.ptr r.edited.addr)
  keep : read h r.row 1=some (.ptr r.fixed.addr)
  target : read h r.row 2=some (.ptr r.contact.addr)

def reg (left : Bool) : Reg := if left then 39 else 38
def slot (r : Option Record) := (r.map (fun u => Word.ptr u.row)).getD .nil
def neighbor (left : Bool) : Fin 9 := if left then 1 else 8

def ports (left edited : Bool) : Code :=
  if edited then .seq (load (reg left) 0 36) (load 0 (neighbor left) 37)
  else .seq (load (reg left) 1 36) (load (reg left) 2 37)

def source (d left edited : Bool) : Routine R F :=
  .branch (.equal (reg left) 5) (.skip R F)
    (.seq 5 ((ports left edited).code 5) (checkedSave (if edited then d else !d) edited))

def cost (d left edited : Bool) := (ports left edited).cost+1+checkedCost (if edited then d else !d) edited+1

def proposed (edited : Bool) (p : Cell) (near : Option Cell) (r : Option Record) : Option (Cell×Cell) :=
  r.bind fun u => if edited then offer true p u.edited near else offer false p u.fixed (some u.contact)

def kept (r : Reg) : Prop := r∉[18,24,25,26,27,30,31,34,36,37]

theorem source_run (s : Mem) (d left edited : Bool) (p : Cell) (near : Option Cell) (r : Option Record)
    (bank : Bool→List Saved) (rep : BankRep s bank) (pivot : s.reg 0=.ptr p.addr) (nul : s.reg 5=.nil)
    (address : s.reg (reg left)=slot r) (entries : ∀ u∈r,u.Stored s.heap)
    (link : read s.heap p.addr (neighbor left)=some (word near))
    (valid : ∀ pair∈proposed edited p near r,HasPayload s.heap pair.1 ∧ HasPayload s.heap pair.2 ∧ pair.1.point.1≠pair.2.point.1) :
    let o := proposed edited p near r
    ∃ t,(source d left edited).Runs s t (cost d left edited) (s.size+1) ∧
      Allocated s.heap t.heap (privateId (fresh s) o) ∧ BankRep t (added bank (if edited then d else !d) (fresh s) o) ∧
      ∀ r,kept r → t.reg r=s.reg r := by
  cases r with
  | none =>
    have flag : (Comparison.equal (reg left) 5).target s=some true := by simp [Comparison.target,address,slot,nul]
    have run := Routine.branch_runs (P:=Routine.skip R F)
      (Q:=Routine.seq 5 ((ports left edited).code 5) (checkedSave (if edited then d else !d) edited)) flag (Routine.skip_runs s)
    exact ⟨s,run.mono (by simp [cost]) (by simp),Allocated.nil,rep,fun _ _ => rfl⟩
  | some r =>
    have ptr : s.reg (reg left)=.ptr r.row := address
    have present := entries r rfl
    let a := if edited then r.edited else r.fixed
    let b := if edited then near else some r.contact
    let u := (s.put 36 (.ptr a.addr)).put 37 (word b)
    have test : (Comparison.equal (reg left) 5).target s=some false := by simp [Comparison.target,ptr,nul]
    have pick : (ports left edited).exec s=some u := by
      cases edited
      · have fr := read_exec (s:=s) (d:=36) ptr present.keep
        have still : (s.put 36 (.ptr r.fixed.addr)).reg (reg left)=.ptr r.row :=
          (Function.update_of_ne (by cases left <;> decide : reg left≠36) ..).trans ptr
        have to_ := read_exec (s:=s.put 36 (.ptr r.fixed.addr)) (d:=37) still present.target
        simp only [ports,Bool.false_eq_true,ite_false,Script.exec,fr,Option.bind_some,u,a,b,word,Option.map_some,Option.getD_some]
        exact to_
      · have fr := read_exec (s:=s) (d:=36) ptr present.edit
        have to_ := read_exec (s:=s.put 36 (.ptr r.edited.addr)) (b:=0) (d:=37) pivot link
        simpa only [ports,ite_true,Script.exec,fr,Option.bind_some,u,a,b,word] using to_
    have held (i : Reg) (h : i≠36) (h' : i≠37) : u.reg i=s.reg i := (Function.update_of_ne h' ..).trans (Function.update_of_ne h ..)
    have same : BankRep u bank := ⟨rep.dirs,fun side f => (held _ (by cases side <;> cases f <;> decide)
      (by cases side <;> cases f <;> decide)).trans (rep.heads side f)⟩
    have proposal : offer edited p a b=proposed edited p near (some r) := by cases edited <;> rfl
    obtain ⟨t,run,al,bank',regs⟩ := checked_save u (if edited then d else !d) edited p a b bank same rfl rfl
      ((held 0 (by decide) (by decide)).trans pivot) ((held _ (by decide) (by decide)).trans nul) (fun obj m => valid obj (proposal ▸ m))
    have batch := Routine.branch_runs (P:=Routine.skip R F) (Q:=Routine.seq 5 ((ports left edited).code 5)
      (checkedSave (if edited then d else !d) edited)) test (Routine.seq_runs 5 (Script.sound _ 5 pick).1 run)
    rw [proposal] at al bank'
    refine ⟨t,batch.mono (by simp [cost,Nat.add_assoc]) (by change max s.size (max s.size (s.size+1))≤_;omega),al,bank',?_⟩
    intro k hk
    simp only [kept,List.mem_cons,not_or] at hk
    exact (regs k (by simp only [List.mem_cons,not_or];tauto)).trans (held k (by tauto) (by tauto))

end Capture
end DCH.Merger.Physical.BridgeCode
