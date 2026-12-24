module

public import DCH.Merger.Machine.BridgeRayRetirement

/-! Extend one field-four retirement list with the missing old ray records
of the given orientation. Each slot needs two reads, three comparisons
and at most one pointer write and register copy. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.BridgeCode.RayScan
open PointerMachine FingerTree.Code SourceSplice Overlay
open scoped Classical

def lostRay (J : Inputs) (old : Ray → Option RayRow) (i : Ray) :=
  (old i).filter (fun e => directed i.2 e∉J.eventSet)

def retirePort (dir : Bool) : Reg := if dir then 46 else 42

def retireSlot (i : Ray) : Code :=
  .seq (load 38 (addressField (false,i.2)) 70) <|
  .seq (load 38 (addressField (true,i.2)) 71) <|
  .branch (.equal (backup i) 5) .skip <|
  .branch (.equal (backup i) 70) .skip <|
  .branch (.equal (backup i) 71) .skip <|
  .seq (putField (backup i) 4 (retirePort i.2)) (assign (.copy (backup i) (retirePort i.2)))

def entryOf (dir : Bool) (e : RayRow) : ℕ×Tagged := (e.addr,directed dir e)
def lostEntries (J : Inputs) (old : Ray → Option RayRow) (i : Ray) :=
  ((lostRay J old i).map (entryOf i.2)).toList

private theorem rowWord_address {r : Option RayRow} {a : ℕ} :
    rowWord r=.ptr a ↔ ∃e∈r,e.addr=a := by cases r <;> simp [rowWord]

theorem retire_slot (s : Mem) (dir : ℕ) (i : Ray) (J : Inputs)
    (old now : Ray→Option RayRow) (xs : List (ℕ×Tagged))
    (table : Table s.heap dir now) (port : s.reg 38=.ptr dir)
    (saved : Backup s old) (nil_ : s.reg 5=.nil)
    (survives : ∀a∈old i,directed i.2 a∈J.eventSet ↔ ∃g, ∃e∈now (g,i.2),e.addr=a.addr)
    (resident : ∀e∈lostRay J old i,e.addr∈s.heap.keys)
    (away : ∀e∈lostRay J old i,e.addr∉xs.map Prod.fst)
    (head_ : s.reg (retirePort i.2)=nextAt (xs.map Prod.fst) .nil)
    (links : Links s.heap 4 (xs.map Prod.fst) .nil) :
    let ys := lostEntries J old i ++ xs
    ∃t,(retireSlot i).exec s=some t ∧ t.heap.keys=s.heap.keys ∧
      t.reg (retirePort i.2)=nextAt (ys.map Prod.fst) .nil ∧ Links t.heap 4 (ys.map Prod.fst) .nil ∧
      (∀j f, (∀e∈lostRay J old i,j≠e.addr) ∨ f≠4 → read t.heap j f=read s.heap j f) ∧
      ∀k : Reg,k∉[70,71,retirePort i.2] → t.reg k=s.reg k := by
  let u := s.put 70 (rowWord (now (false,i.2)))
  let v := u.put 71 (rowWord (now (true,i.2)))
  have readA : (load 38 (addressField (false,i.2)) 70 : Code).exec s=some u := read_exec port (table _)
  have readB : (load 38 (addressField (true,i.2)) 71 : Code).exec u=some v := read_exec (s:=u) port (table _)
  have reg (k : Reg) (a : k≠70) (b : k≠71) : v.reg k=s.reg k :=
    (Function.update_of_ne b ..).trans (Function.update_of_ne a ..)
  have save : v.reg (backup i)=rowWord (old i) := (reg _ (by rcases i with ⟨g,f⟩;cases g <;> cases f <;> decide)
      (by rcases i with ⟨g,f⟩;cases g <;> cases f <;> decide)).trans (saved i)
  have target := (reg (retirePort i.2) (by cases i.2 <;> decide) (by cases i.2 <;> decide)).trans head_
  have keep (k : Reg) (far : k∉[70,71,retirePort i.2]) := reg k (by simp_all) (by simp_all)
  have nilV : v.reg 5=.nil := (reg _ (by decide) (by decide)).trans nil_
  have aV : v.reg 70=rowWord (now (false,i.2)) := rfl
  have bV : v.reg 71=rowWord (now (true,i.2)) := rfl
  cases m : old i with
  | none =>
    have lost : lostRay J old i=none := by simp [lostRay,m]
    refine ⟨v,by simp [retireSlot,Script.exec,readA,readB,Comparison.target,save,m,rowWord,nilV],rfl,?_,?_,
      fun _ _ _ => rfl,keep⟩
    · simpa [lostEntries,lost] using target
    · simpa [lostEntries,lost,v,u,Store.put] using links
  | some e =>
    have at_ : v.reg (backup i)=.ptr e.addr := save.trans (by rw [m];rfl)
    have cmp : (Comparison.equal (backup i) 5).target v=some false := by simp [Comparison.target,at_,nilV]
    by_cases in_ : directed i.2 e∈J.eventSet
    · have lost : lostRay J old i=none := by simp [lostRay,m,in_]
      obtain ⟨g,a,ma,id_⟩ := (survives e m).mp in_
      have found_ := rowWord_address.mpr ⟨a,ma,id_⟩
      refine ⟨v,?_,rfl,by simpa [lostEntries,lost] using target,by simpa [lostEntries,lost,v,u,Store.put] using links,
        fun _ _ _ => rfl,keep⟩
      simp only [retireSlot,Script.exec,readA,Option.bind_some,readB,cmp,Bool.false_eq_true,ite_false]
      cases g
      · simp [Comparison.target,at_,aV,found_]
      · by_cases hit : v.reg (backup i)=v.reg 70
        · simp [Comparison.target,hit]
        · simp [Comparison.target,at_,bV,found_,show Word.ptr e.addr≠v.reg 70 from at_ ▸ hit]
    · have lost : lostRay J old i=some e := by simp [lostRay,m,in_]
      have absent (g : Bool) : Word.ptr e.addr≠rowWord (now (g,i.2)) :=
        fun eq => in_ ((survives e m).mpr ⟨g,rowWord_address.mp eq.symm⟩)
      let w : Mem := {v with heap:=setField v.heap e.addr 4 (v.reg (retirePort i.2))}
      let t := w.put (retirePort i.2) (.ptr e.addr)
      have live : e.addr∈v.heap.keys := resident e lost
      have put_ : (putField (backup i) 4 (retirePort i.2)).exec v=some w := putField_exec at_ live
      have copy : (assign (.copy (backup i) (retirePort i.2)) : Code).exec w=some t := by
        simp [assign,Script.exec,Atom.exec,Assignment.eval,w,t,at_]
      have frame_ (j) (f : Fin 9) (safe : j≠e.addr ∨ f≠4) : read t.heap j f=read s.heap j f := by
        change read (setField v.heap e.addr 4 _) j f=read v.heap j f
        simp [set_read live,not_and_or.mpr safe]
      refine ⟨t,by simp [retireSlot,Script.exec,readA,readB,Comparison.target,at_,nilV,aV,bV,absent,put_,copy],
        set_keys ..,?_,?_,fun j f safe => frame_ j f (safe.imp_left (fun h => h e lost)),?_⟩
      · simp [lostEntries,lost,entryOf,nextAt,t,Store.put]
      · simp only [lostEntries,lost,Option.map_some,Option.toList_some,List.singleton_append,List.map_cons]
        refine ⟨?_,links.copy (fun j mj => frame_ j 4 (.inl (fun eq => away e lost (eq ▸ mj))))⟩
        simp [entryOf,t,w,Store.put,set_read live,target]
      · intro k far
        exact (Function.update_of_ne (by simp_all : k≠retirePort i.2) ..).trans (keep k far)

end DCH.Merger.Physical.BridgeCode.RayScan
