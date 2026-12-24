module

public import DCH.Merger.Machine.BridgeFiniteUnindexSurvivor

/-! Clear the old finite endpoint index from the actual retirement list and
the two filtered pivot slots. Preserve the pending finite repair queue. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.BridgeCode.RepairBatch.EndpointIndex
open PointerMachine FingerTree.Code SourceSplice Capture RayScan Overlay CertificateDifference
open scoped Classical

theorem fold_keys (ins : Bool) (h : Storage) (es : List Entry) : (es.foldl (paint ins) h).keys=h.keys := by
  induction es generalizing h with
  | nil => rfl
  | cons e es ih => exact (ih (paint ins h e)).trans (paint_keys ..)

theorem Contacts.keep {h k loc room g e c} (orig : Contacts h loc room g e c) (keys : k.keys=h.keys)
    (frame_ : ∀j f,f≠incidentField false → f≠incidentField true → read k j f=read h j f) : Contacts k loc room g e c :=
  ⟨(frame_ _ 3 (by decide) (by decide)).trans orig.mate,(frame_ _ 2 (by decide) (by decide)).trans orig.contact,
   (frame_ _ 2 (by decide) (by decide)).trans orig.back,⟨(frame_ _ 7 (by decide) (by decide)).trans orig.other.first,
     (frame_ _ 3 (by decide) (by decide)).trans orig.other.second,fun l => keys ▸ orig.other.resident l⟩,keys ▸ orig.live⟩

theorem neutral (ins : Bool) {h : Storage} {xs : List Entry} (live : ∀e∈xs,Live h e) (j : ℕ) (f : Fin 9)
    (off : f≠incidentField false) (off' : f≠incidentField true) : read (xs.foldl (paint ins) h) j f=read h j f :=
  fold_miss ins _ _ _ _ live (fun _ _ => by simp [hit,off,off'])

def clearSlot (g : Bool) : Code := .branch (.equal (if g then 67 else 66) 5) .skip (unindex g)

theorem clear_slot {I : Inputs} (s : Mem) (g : Bool) (p : Point) (loc room addr) (o : Option Tagged)
    (nil_ : s.reg 5=.nil) (slot : s.reg (if g then 67 else 66)=name (o.map addr)) (pivot : s.reg 49=.ptr (room p true))
    (old : ∀z∈o,pivotEnd g (RequestQueue.partner I z)=p ∧ ∃c,Contacts s.heap loc room g (RequestQueue.partner I z) c) :
    ∃t,(clearSlot g).exec s=some t ∧ t.heap=(Entries I loc room addr o.toList).foldl (paint false) s.heap ∧
      ∀k : Reg,k≠68 → k≠69 → t.reg k=s.reg k := by
  cases o with
  | none => exact ⟨s,by simp [clearSlot,Script.exec,Comparison.target,slot,nil_,name],rfl,fun _ _ _ => rfl⟩
  | some z =>
    obtain ⟨at_,c,contact⟩ := old z rfl
    obtain ⟨t,write,heap,reg⟩ := unindex_exec g s loc room (RequestQueue.partner I z) (addr z) c contact (at_ ▸ pivot) nil_
    exact ⟨t,by simp [clearSlot,Script.exec,Comparison.target,slot,nil_,name,write],heap,reg⟩

def enter : Code := .seq (assign (.copy 36 75)) (assign (.copy 42 36))
def leave : Code := assign (.copy 75 36)
def purge : Routine R F := .seq 5 (enter.code 5) <| .seq 5 (program false 4) <|
  .seq 5 ((clearSlot false).code 5) <| .seq 5 ((clearSlot true).code 5) (leave.code 5)

def purgeCost (n : ℕ) := enter.cost+1+(FiniteQueue.mark.cost+1+(((advance false 4).cost+2)*n+1)+1+
  ((clearSlot false).cost+1+((clearSlot true).cost+1+leave.cost)))

theorem purge_run {I : Inputs} (s : Mem) (p : Point) (loc room addr) (lost : List Tagged) (o : Bool→Option Tagged)
    (nil_ : s.reg 5=.nil) (zero : s.reg 19=.scalar 0) (cursor : s.reg 42=nextAt (lost.map addr) .nil)
    (links : Links s.heap 4 (lost.map addr) .nil) (st : ∀e∈Entries I loc room addr lost,Stored s.heap e)
    (slots : ∀g : Bool,s.reg (if g then 67 else 66)=name ((o g).map addr)) (pivot : s.reg 49=.ptr (room p true))
    (old : ∀g z,z∈o g → pivotEnd g (RequestQueue.partner I z)=p ∧ ∃c,Contacts s.heap loc room g (RequestQueue.partner I z) c) :
    let del := lost++(o false).toList++(o true).toList
    ∃t,purge.Runs s t (purgeCost lost.length) s.size ∧ t.heap=(Entries I loc room addr del).foldl (paint false) s.heap ∧
      ∀k : Reg,k∉[37,68,69,75] → t.reg k=s.reg k := by
  let lostRows := Entries I loc room addr lost
  let left := Entries I loc room addr (o false).toList
  let right := Entries I loc room addr (o true).toList
  let start := (s.put 75 (s.reg 36)).put 36 (s.reg 42)
  have cp : enter.exec s=some start := by simp [enter,Script.exec,assign,Atom.exec,Assignment.eval,start,Store.put]
  have ids : lostRows.map Entry.event=lost.map addr := by simp [lostRows,Entries,entry,Function.comp_def]
  obtain ⟨u,retired,heapU,uReg⟩ := run false 4 (by decide) (by decide) start lostRows st (ids ▸ links) nil_ zero (ids ▸ cursor)
  have ku : u.heap.keys=s.heap.keys := heapU ▸ fold_keys false s.heap lostRows
  have fu (j f) (l : f≠incidentField false) (r : f≠incidentField true) : read u.heap j f=read s.heap j f :=
    heapU ▸ neutral false (fun e m => (st e m).live) j f l r
  have view (g : Bool) (z : Tagged) (mz : z∈o g) : pivotEnd g (RequestQueue.partner I z)=p ∧ ∃c,Contacts u.heap loc room g (RequestQueue.partner I z) c := by
    obtain ⟨at_,c,rc⟩ := old g z mz;exact ⟨at_,c,rc.keep ku fu⟩
  have nU := (uReg 5 (by decide)).trans (show start.reg 5=.nil from nil_)
  have pU := (uReg 49 (by decide)).trans (show start.reg 49=.ptr (room p true) from pivot)
  obtain ⟨v,clrA,heapV,vReg⟩ := clear_slot u false p loc room addr (o false) nU ((uReg 66 (by decide)).trans (slots false)) pU (view false)
  have kv : v.heap.keys=u.heap.keys := heapV ▸ fold_keys false u.heap left
  have liveLeft (e) (m : e∈left) : Live u.heap e := by
    obtain ⟨z,mz,rfl⟩ := List.mem_map.mp m
    obtain ⟨_,c,rc⟩ := view false z (Option.mem_toList.mp mz)
    exact ⟨rc.other.resident false,rc.live⟩
  have fv (j f) (l : f≠incidentField false) (r : f≠incidentField true) : read v.heap j f=read u.heap j f :=
    heapV ▸ neutral false liveLeft j f l r
  obtain ⟨w,clrB,heapW,wReg⟩ := clear_slot v true p loc room addr (o true)
    ((vReg 5 (by decide) (by decide)).trans nU) ((vReg 67 (by decide) (by decide)).trans ((uReg 67 (by decide)).trans (slots true)))
    ((vReg 49 (by decide) (by decide)).trans pU) (fun z mz => by
      obtain ⟨at_,c,rc⟩ := view true z mz;exact ⟨at_,c,rc.keep kv fv⟩)
  let t := w.put 36 (s.reg 36)
  have parked : w.reg 75=s.reg 36 := (wReg 75 (by decide) (by decide)).trans ((vReg 75 (by decide) (by decide)).trans (uReg 75 (by decide)))
  have release : leave.exec w=some t := by simp [leave,assign,Script.exec,Atom.exec,Assignment.eval,t,parked]
  have all_ := Routine.seq_runs 5 (Script.sound _ 5 cp).1 (Routine.seq_runs 5 retired (Routine.seq_runs 5 (Script.sound _ 5 clrA).1
    (Routine.seq_runs 5 (Script.sound _ 5 clrB).1 (Script.sound _ 5 release).1)))
  have kw : w.heap.keys=v.heap.keys := heapW ▸ fold_keys false v.heap right
  refine ⟨t,all_.mono (by simp [purgeCost,lostRows,Entries]) (by simp [start,Store.size,Store.put,ku,kv,kw]),?_,?_⟩
  · change w.heap=_
    simp only [Entries,List.map_append,List.foldl_append,heapW,heapV,heapU,start,Store.put]
    rfl
  · intro k m
    by_cases back : k=36
    · subst k;rfl
    simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at m
    have eq := (wReg k m.2.1 m.2.2.1).trans ((vReg k m.2.1 m.2.2.1).trans (uReg k (by simp [back,m])))
    simpa [t,start,Store.put,back,m] using eq

end DCH.Merger.Physical.BridgeCode.RepairBatch.EndpointIndex
