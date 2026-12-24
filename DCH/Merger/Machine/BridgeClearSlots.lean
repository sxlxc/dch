module

public import DCH.Merger.Machine.BridgeFindPublish
public import DCH.Merger.Machine.BridgeRemove

/-! Remove the two reciprocal slot entries of each old incident mixed
edge. Both public endpoints are found through the archived contact and
its backlink. Field zero is the occupancy mark. All certificate index
fields and all stored contact fields survive the operation. -/

@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.BridgeCode.Capture
open PointerMachine FingerTree.Code SourceSplice
open scoped Classical

def purgeSlot (l : Bool) : Code := .branch (.equal (reg l) 5) .skip <|
  .seq (load (reg l) 2 33) <| .seq (load 33 2 34) <| .seq (load 34 7 32) <|
  .seq (if l then load 32 3 32 else .skip) <| .seq (putField (reg l) 0 5) (putField 32 0 5)

def addresses (l : Bool) (p : Point) (room : Point→Bool→ℕ) (raw : Option Data) :=
  (raw.map (fun x => [room p l,room x.contact.point (!l)])).getD []

def unmark (h : Storage) (ids : List ℕ) := ids.foldl (fun k i => setField k i 0 .nil) h

theorem unmark_keys (h : Storage) (ids : List ℕ) : (unmark h ids).keys=h.keys := by
  induction ids generalizing h with
  | nil => rfl
  | cons i ids ih => exact (ih (setField h i 0 .nil)).trans (set_keys ..)

theorem unmark_read {h : Storage} {ids : List ℕ} (live : ∀ i∈ids,i∈h.keys) (j : ℕ) (f : Fin 9) :
    read (unmark h ids) j f=if j∈ids ∧ f=0 then some .nil else read h j f := by
  induction ids generalizing h with
  | nil => simp [unmark]
  | cons i ids ih =>
    rw [show unmark h (i::ids)=unmark (setField h i 0 .nil) ids from rfl,ih (fun k m => by simpa only [set_keys] using live k (.tail _ m)),set_read (live _ List.mem_cons_self)]
    by_cases eq : j=i <;> by_cases mem : j∈ids <;> by_cases field : f=0 <;> simp [eq,mem,field]

structure PurgeInput (h : Storage) (loc : Point→ℕ) (room : Point→Bool→ℕ) (p : Point) (l : Bool) (raw : Option Data) : Prop where
  row : ∀ x∈raw,read h (room p l) 2=some (.ptr x.contact.addr)
  back : ∀ x∈raw,read h x.contact.addr 2=some (.ptr (loc x.contact.point))
  remote : ∀ x∈raw,Room h loc room x.contact.point
  resident : room p l∈h.keys

theorem PurgeInput.live {h loc room p l raw} (v : PurgeInput h loc room p l raw) :
    ∀ i∈addresses l p room raw,i∈h.keys := by
  intro i m
  cases raw with
  | none => simp [addresses] at m
  | some x =>
    simp only [addresses,Option.map_some,Option.getD_some,List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl;exact v.resident;exact (v.remote x rfl).resident _

theorem PurgeInput.kept {h loc room p l raw} (v : PurgeInput h loc room p l raw) {ids}
    (live : ∀ i∈ids,i∈h.keys) : PurgeInput (unmark h ids) loc room p l raw := by
  have frame (i) (f : Fin 9) (ne : f≠0) : read (unmark h ids) i f=read h i f := by simp [unmark_read live,ne]
  refine ⟨fun x m => (frame _ 2 (by decide)).trans (v.row x m),fun x m => (frame _ 2 (by decide)).trans (v.back x m),?_,by simpa only [unmark_keys] using v.resident⟩
  intro x m;let r := v.remote x m
  exact ⟨(frame _ 7 (by decide)).trans r.first,(frame _ 3 (by decide)).trans r.second,fun b => by simpa only [unmark_keys] using r.resident b⟩

theorem purge_slot (s : Mem) (l : Bool) (p : Point) (raw : Option Data) (loc : Point→ℕ) (room : Point→Bool→ℕ)
    (input : PurgeInput s.heap loc room p l raw) (ptr : s.reg (reg l)=slot (descriptor raw (room p l))) (nil_ : s.reg 5=.nil) :
    ∃ t,(purgeSlot l).exec s=some t ∧ t.heap=unmark s.heap (addresses l p room raw) ∧
      ∀ k,k∉[32,33,34] → t.reg k=s.reg k := by
  cases raw with
  | none => exact ⟨s,by simp [purgeSlot,Script.exec,Comparison.target,ptr,slot,descriptor,nil_],rfl,fun _ _ => rfl⟩
  | some x =>
    let r := input.remote x rfl
    let u := s.put 33 (.ptr x.contact.addr)
    let v := u.put 34 (.ptr (loc x.contact.point))
    let w := v.put 32 (.ptr (room x.contact.point true))
    let t := if l then w.put 32 (.ptr (room x.contact.point false)) else w
    have cur : s.reg (reg l)=.ptr (room p l) := ptr
    have a : (load (reg l) 2 33 : Code).exec s=some u := read_exec cur (input.row _ rfl)
    have b : (load 33 2 34 : Code).exec u=some v := read_exec rfl (input.back _ rfl)
    have c : (load 34 7 32 : Code).exec v=some w := read_exec rfl r.first
    have e : (if l then (load 32 3 32 : Code) else .skip).exec w=some t := by cases l; rfl;exact read_exec rfl r.second
    have remote : t.reg 32=.ptr (room x.contact.point (!l)) := by cases l <;> rfl
    have keep (k : Reg) (n : k∉[32,33,34]) : t.reg k=s.reg k := by
      simp only [List.mem_cons,not_or] at n;cases l <;> simp [t,w,v,u,Store.put,n]
    have ht : t.heap=s.heap := by cases l <;> rfl
    let u' : Mem := {t with heap:=setField t.heap (room p l) 0 .nil}
    let end_ : Mem := {u' with heap:=setField u'.heap (room x.contact.point (!l)) 0 .nil}
    have null := (keep 5 (by decide)).trans nil_
    have first : (putField (reg l) 0 5 : Code).exec t=some u' := by
      simpa only [u',null] using putField_exec (s:=t) (f:=0) (v:=5)
        ((keep _ (by cases l <;> decide)).trans cur) (ht ▸ input.resident)
    have second : (putField 32 0 5 : Code).exec u'=some end_ := by
      have live : room x.contact.point (!l)∈u'.heap.keys := by simp only [u',set_keys,ht];exact r.resident _
      have n : u'.reg 5=.nil := null
      simpa only [end_,n] using putField_exec (s:=u') (f:=0) (v:=5) remote live
    exact ⟨end_,by simp only [purgeSlot,Script.exec,Comparison.target,cur,nil_,reduceCtorEq,decide_false,Option.bind_some,ite_false,a,b,c,e,first,second],
      by simp [end_,u',ht,addresses,unmark],keep⟩

def purge : Code := .seq (purgeSlot false) (purgeSlot true)
def touched (p : Point) (room : Point→Bool→ℕ) (raw : Bool→Option Data) :=
  addresses false p room (raw false)++addresses true p room (raw true)

theorem purge_run (s : Mem) (p : Point) (raw : Bool→Option Data) (loc : Point→ℕ) (room : Point→Bool→ℕ)
    (input : ∀ l,PurgeInput s.heap loc room p l (raw l)) (ptr : ∀ l,s.reg (reg l)=slot (descriptor (raw l) (room p l))) (nil_ : s.reg 5=.nil) :
    ∃ t,(purge.code 5).Runs s t purge.cost s.size ∧ t.heap=unmark s.heap (touched p room raw) ∧
      ∀ k,k∉[32,33,34] → t.reg k=s.reg k := by
  obtain ⟨u,first,heap,regs⟩ := purge_slot s false p (raw false) loc room (input false) (ptr false) nil_
  obtain ⟨t,second,last,keep⟩ := purge_slot u true p (raw true) loc room (heap ▸ (input true).kept (input false).live)
    ((regs _ (by decide)).trans (ptr true)) ((regs _ (by decide)).trans nil_)
  have act : purge.exec s=some t := by simp only [purge,Script.exec,first,Option.bind_some,second]
  exact ⟨t,(Script.sound _ 5 act).1,by simp [last,heap,touched,unmark],fun k n => (keep k n).trans (regs k n)⟩

end DCH.Merger.Physical.BridgeCode.Capture
