module

public import DCH.Merger.Machine.BridgeCaptureThreads

/-! Two permanent descriptor rows per public locator. Its seventh field
points to the outgoing row, whose third field points to the incoming
row. A null first field denotes an empty slot. Remove follows these
pointers from the pivot shell before it detaches the old source links. -/

@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.BridgeCode.Capture
open PointerMachine FingerTree.Code SourceSplice
open scoped Classical

structure Data where
  facing : Cell
  other : Cell
  contact : Cell

def Data.atRow (x : Data) (i : ℕ) : Record := ⟨i,x.facing,x.other,x.contact⟩
def descriptor (o : Option Data) (i : ℕ) := o.map (fun x => x.atRow i)

structure Slots (h : Storage) (handle : ℕ) (room : Bool→ℕ) (raw : Bool→Option Data) : Prop where
  first : read h handle 7=some (.ptr (room true))
  second : read h (room true) 3=some (.ptr (room false))
  empty : ∀ l,raw l=none → read h (room l) 0=some .nil
  used : ∀ l x,raw l=some x → (x.atRow (room l)).Stored h

def testSlot (r : Reg) : Code := .seq (load r 0 30) (.branch (.equal 30 5) (assign (.clear r)) .skip)
def openSlots : Code := .seq (load 0 2 30) <| .seq (load 30 7 39) <| .seq (load 39 3 38) <|
  .seq (testSlot 39) (testSlot 38)

private theorem test_slot (s : Mem) (r : Reg) (ne : r≠30) (i : ℕ) (raw : Option Data) (ptr : s.reg r=.ptr i)
    (no : raw=none → read s.heap i 0=some .nil) (yes : ∀ x,raw=some x → (x.atRow i).Stored s.heap) (nul : s.reg 5=.nil) :
    ∃ t,(testSlot r).exec s=some t ∧ t.heap=s.heap ∧ t.reg r=slot (descriptor raw i) ∧
      ∀ k,k≠30 → k≠r → t.reg k=s.reg k := by
  cases raw with
  | none =>
    let u := s.put 30 .nil
    let t := u.put r .nil
    have load_ : (load r 0 30 : Code).exec s=some u := read_exec ptr (no rfl)
    have same : (Comparison.equal 30 5).target u=some true := by simp [Comparison.target,u,Store.put,nul]
    exact ⟨t,by simp [testSlot,Script.exec,load_,same,assign,Atom.exec,Assignment.eval,t],rfl,
      by simp [t,Store.put,slot,descriptor],fun k n m => (Function.update_of_ne m ..).trans (Function.update_of_ne n ..)⟩
  | some x =>
    let u := s.put 30 (.ptr x.facing.addr)
    have load_ : (load r 0 30 : Code).exec s=some u := read_exec ptr (yes x rfl).edit
    have no_ : (Comparison.equal 30 5).target u=some false := by simp [Comparison.target,u,Store.put,nul]
    exact ⟨u,by simp [testSlot,Script.exec,load_,no_],rfl,(Function.update_of_ne ne ..).trans ptr,
      fun k n _ => Function.update_of_ne n ..⟩

theorem open_slots (s : Mem) (p : Cell) (handle : ℕ) (room : Bool→ℕ) (raw : Bool→Option Data)
    (slots : Slots s.heap handle room raw) (base : s.reg 0=.ptr p.addr)
    (back : read s.heap p.addr 2=some (.ptr handle)) (nil_ : s.reg 5=.nil) :
    ∃ u,openSlots.exec s=some u ∧ u.heap=s.heap ∧ (∀ l,u.reg (reg l)=slot (descriptor (raw l) (room l))) ∧
      ∀ k,k∉[30,38,39] → u.reg k=s.reg k := by
  let a := s.put 30 (.ptr handle)
  let b := a.put 39 (.ptr (room true))
  let v := b.put 38 (.ptr (room false))
  have rd : (load 0 2 30 : Code).exec s=some a := read_exec base back
  have l : (load 30 7 39 : Code).exec a=some b := read_exec rfl slots.first
  have r : (load 39 3 38 : Code).exec b=some v := read_exec rfl slots.second
  obtain ⟨m,first,mem,port,keep⟩ := test_slot v 39 (by decide) (room true) (raw true) rfl (slots.empty true) (slots.used true) nil_
  obtain ⟨t,last,heap,port',same⟩ := test_slot m 38 (by decide) (room false) (raw false) ((keep 38 (by decide) (by decide)).trans rfl)
    (mem ▸ slots.empty false) (mem ▸ slots.used false) ((keep 5 (by decide) (by decide)).trans nil_)
  refine ⟨t,by simp only [openSlots,Script.exec,rd,Option.bind_some,l,r,first,last],heap.trans mem,?_,?_⟩
  · intro dir;cases dir;exact port';exact (same 39 (by decide) (by decide)).trans port
  · intro k safe;simp only [List.mem_cons,not_or] at safe
    rw [same _ safe.1 safe.2.1,keep _ safe.1 safe.2.2.1];simp [v,b,a,Store.put,safe]

end DCH.Merger.Physical.BridgeCode.Capture
