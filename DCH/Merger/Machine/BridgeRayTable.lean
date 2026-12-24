module

public import DCH.Merger.Machine.BridgeRayReconcile

/-! Four optional stable ray equality addresses occupy the unused fields
of the resident finger directory. Each source update retains the old
addresses in registers while it revisits the four actual source boundaries. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.BridgeCode.RayScan
open PointerMachine FingerTree.Code SourceSplice Overlay
open scoped Classical

def addressField (i : Ray) : Fin 9 := if i.1 then (if i.2 then 5 else 2) else (if i.2 then 1 else 0)
def backup (i : Ray) : Reg := if i.1 then (if i.2 then 9 else 8) else (if i.2 then 7 else 6)

def Table (h : Storage) (dir : ℕ) (rows : Ray→Option RayRow) :=
  ∀i,read h dir (addressField i)=some (rowWord (rows i))
def Correct (J : Inputs) (rows : Ray→Option RayRow) := ∀i,(rows i).map (directed i.2)=issued J i.1 i.2
def Stamped (h : Storage) (rows : Ray→Option RayRow) := ∀i,∀e∈rows i,e.Stored h
def Backup (s : Mem) (rows : Ray→Option RayRow) := ∀i,s.reg (backup i)=rowWord (rows i)

def saveRay (i : Ray) : Code := load 38 (addressField i) (backup i)
def snapshot : Code := .seq (saveRay (false,false)) <| .seq (saveRay (false,true)) <| .seq (saveRay (true,false)) (saveRay (true,true))

theorem snapshot_run (s : Mem) (dir : ℕ) (rows : Ray→Option RayRow) (tab : Table s.heap dir rows) (port : s.reg 38=.ptr dir) :
    ∃t,snapshot.exec s=some t ∧ t.heap=s.heap ∧ Backup t rows ∧ ∀k : Reg,k∉[6,7,8,9] → t.reg k=s.reg k := by
  let a := s.put 6 (rowWord (rows (false,false)))
  let b := a.put 7 (rowWord (rows (false,true)))
  let c := b.put 8 (rowWord (rows (true,false)))
  let t := c.put 9 (rowWord (rows (true,true)))
  have a_ : (saveRay (false,false)).exec s=some a := read_exec port (tab _)
  have b_ : (saveRay (false,true)).exec a=some b := read_exec (s:=a) port (tab _)
  have c_ : (saveRay (true,false)).exec b=some c := read_exec (s:=b) port (tab _)
  have t_ : (saveRay (true,true)).exec c=some t := read_exec (s:=c) port (tab _)
  refine ⟨t,by simp [snapshot,Script.exec,a_,b_,c_,t_],rfl,?_,?_⟩
  · rintro ⟨g,f⟩;cases g <;> cases f <;> rfl
  · intro k h;simp only [List.mem_cons,not_or] at h;simp [t,c,b,a,Store.put,h]

theorem row_ne_dir {h dir xs e} (d : Directory h dir xs) (v : RayRow.Stored e h) : e.addr≠dir := by
  intro eq
  obtain ⟨w,_,_,_,raw⟩ := v
  have finger := d (true,true)
  change read h dir 7=some (word (atRay xs true true).head?) at finger
  rw [eq,finger] at raw
  cases h : (atRay xs true true).head? <;> simp [h,word] at raw

private theorem extend_read {h k : Storage} (ex : ∀j∈h.keys,k.lookup j=h.lookup j) {i f w}
    (rd : read h i f=some w) : read k i f=some w := by
  obtain ⟨row,lk,hw⟩ := fetch rd
  simp [FingerTree.Code.read,ex _ (Finmap.mem_of_lookup_eq_some lk),lk,hw]

def record (i : Ray) : Code := putField 38 (addressField i) 37
def recordRay (i : Ray) : Routine R F := .seq 5 (reconcile i.1 i.2) ((record i).code 5)
def recordCost (i : Ray) := registerCost i.1 i.2+1+(record i).cost

theorem record_ray (s : Mem) (J : Inputs) (i : Ray) (gp : GeneralPosition J.points) (dis : exclusive J)
    (xs : Bool→List Cell) (roots : Bool→ℕ) (threads : ∀i,Thread s.heap (roots i) (xs i))
    (pts : ∀i,(xs i).map Cell.point=UpperChain (J.side i).toFinset) (hdr : ∀i,s.reg (header i)=.ptr (roots i))
    (dir : ℕ) (port : s.reg 38=.ptr dir) (cache : Directory s.heap dir xs) (old : Ray→Option RayRow)
    (tabs : Backup s old) (stored : Stamped s.heap old) (nil_ : s.reg 5=.nil) (zero : s.reg 19=.scalar 0) :
    ∃(t : Mem) (o : Option RayRow),(recordRay i).Runs s t (recordCost i) (s.size+1) ∧
      o.map (directed i.2)=issued J i.1 i.2 ∧ read t.heap dir (addressField i)=some (rowWord o) ∧
      (∀e∈o,e.Stored t.heap) ∧ (∀e∈o,∀x∈choose e.point (old (false,i.2)) (old (true,i.2)),e=x) ∧
      (∀e∈o,choose e.point (old (false,i.2)) (old (true,i.2))=none → e.addr=fresh s) ∧
      (∀ j∈s.heap.keys,∀f,j≠dir ∨ f≠addressField i → read t.heap j f=read s.heap j f) ∧
      t.size=s.size+(o.filter (fun e => (choose e.point (old (false,i.2)) (old (true,i.2))).isNone)).isSome.toNat := by
  obtain ⟨u,o,call,tag,id_,resident,again,born,ext,sz,hold⟩ := reconcile_ray s J i.1 i.2 gp dis xs roots threads pts hdr dir port cache nil_ zero
    (old (false,i.2)) (old (true,i.2)) (stored _) (stored _) (tabs (false,i.2)) (tabs (true,i.2))
  have cacheU : Directory u.heap dir xs := fun v => extend_read ext (cache v)
  have live : dir∈u.heap.keys := Finmap.mem_of_lookup_eq_some (fetch (cacheU (false,false))).choose_spec.1
  let t : Mem := {u with heap:=setField u.heap dir (addressField i) (u.reg 37)}
  have put_ : (record i).exec u=some t := putField_exec (hold.trans port) live
  have frame_ (a f) (safe : a≠dir ∨ f≠addressField i) : read t.heap a f=read u.heap a f := by
    change read (setField ..) _ _=_;rw [set_read live];rcases safe with ne|ne <;> simp [ne]
  have small : u.size≤s.size+1 := by rw [sz];cases (o.filter _).isSome <;> simp
  refine ⟨t,o,(Routine.seq_runs 5 call (Script.sound _ 5 put_).1).mono le_rfl (by simp [small]),tag,
    by simp [t,set_read live,id_],?_,again,born,?_,?_⟩
  · intro e m
    have old_ := resident e m
    have neq := row_ne_dir cacheU old_
    obtain ⟨v,pos,x,y,den⟩ := old_
    exact ⟨v,pos,(frame_ _ _ (.inl neq)).trans x,(frame_ _ _ (.inl neq)).trans y,(frame_ _ _ (.inl neq)).trans den⟩
  · intro j m f far
    exact (frame_ j f far).trans (by simp only [FingerTree.Code.read,ext _ m])
  · change (setField ..).keys.card=_;rw [set_keys];exact sz

end DCH.Merger.Physical.BridgeCode.RayScan
