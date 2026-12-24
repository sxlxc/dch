module

public import DCH.Merger.Machine.BridgeRayTablePass

/-! Creation builds the finger and equality directories from the two
source threads. Replacement revisits all four ray boundaries after the
amortized finger update. Fresh identities and retained identities are
distinguished by the execution itself. -/

@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.BridgeCode.RayScan
open PointerMachine FingerTree.Code SourceSplice Overlay Capture
open Publish (Allocated)
open scoped Classical

def updateAddresses : Routine (R+R) F := .seq (low 5) ((snapshot.code 5).bank R) (registration allRays)
def updateCost := snapshot.cost+1+registrationTime allRays

theorem update_addresses (s : Mem) (extra : Reg→Word) (J : Inputs) (gp : GeneralPosition J.points) (dis : exclusive J)
    (xs : Bool→List Cell) (roots : Bool→ℕ) (threads : ∀i,Thread s.heap (roots i) (xs i))
    (pts : ∀i,(xs i).map Cell.point=UpperChain (J.side i).toFinset) (hdr : ∀i,s.reg (header i)=.ptr (roots i))
    (dir : ℕ) (private_ : Foreign dir xs roots) (port : s.reg 38=.ptr dir) (cache : Directory s.heap dir xs)
    (old : Ray→Option RayRow) (table : Table s.heap dir old) (stored : Stamped s.heap old) (nil_ : s.reg 5=.nil) (zero : s.reg 19=.scalar 0) :
    ∃(t : Mem) (tmp : Reg→Word) (rows : Ray→Option RayRow),
      updateAddresses.Runs (s.extend extra) (t.extend tmp) updateCost (s.size+4) ∧ t.size≤s.size+4 ∧
      Correct J rows ∧ Table t.heap dir rows ∧ Stamped t.heap rows ∧ Directory t.heap dir xs ∧ Backup t old ∧
      (∀i,∀e∈rows i,∀z∈choose e.point (old (false,i.2)) (old (true,i.2)),e=z) ∧
      (∀i,∀e∈rows i,choose e.point (old (false,i.2)) (old (true,i.2))=none → e.addr∉s.heap.keys) ∧
      FreshApart allRays old rows ∧ AllocationCover s.heap t.heap rows ∧
      (∀j∈s.heap.keys,∀f,(j≠dir ∨ ∀i,f≠addressField i) → read t.heap j f=read s.heap j f) ∧
      ∀k : Reg,k∉[6,7,8,9] → t.reg k=s.reg k := by
  obtain ⟨u,copy,hu,ports,keep⟩ := snapshot_run s dir old table port
  obtain ⟨t,tmp,rows,walk,regs,sz,tab,st,cache',acts,_,known,born,distinct,covered,frame_⟩ := registration_run allRays u extra J gp dis xs roots
    (hu ▸ threads) pts (fun g => (keep _ (by cases g <;> decide)).trans (hdr g)) dir private_ ((keep _ (by decide)).trans port)
    (hu ▸ cache) old old ports (hu ▸ stored) (hu ▸ table) (hu ▸ stored) ((keep _ (by decide)).trans nil_) ((keep _ (by decide)).trans zero)
  have all_ (i : Ray) : i∈allRays := by obtain ⟨g,b⟩ := i;cases g <;> cases b <;> decide
  have size : u.size=s.size := congrArg (fun h => h.keys.card) hu
  have call := Routine.seq_runs (low 5) ((snapshot.code 5).bank_runs extra (Script.sound _ 5 copy).1) walk
  refine ⟨t,tmp,rows,call.mono le_rfl (by change max s.size (u.size+4)≤_;rw [size];omega),?_,
    fun i => acts i (all_ i),tab,st,cache',fun i => (congrFun regs _).trans (ports i),
    fun i => known i (all_ i),fun i e m k => hu ▸ born i (all_ i) e m k,
    distinct,hu ▸ covered (by decide),fun j m f far => hu ▸ (frame_ _ (hu ▸ m) f (far.imp_right (fun h i _ => h i))),fun k n => (congrFun regs k).trans (keep k n)⟩
  change t.size≤u.size+4 at sz;omega

def createAddresses : Routine (R+R) F := .seq (low 5) (createDirectory.bank R) updateAddresses
def creationCost (xs : Bool→List Cell) := 2+costList (fun i => seedCost i.1 i.2 (xs i.1).length) allRays+1+updateCost

theorem create_addresses (s : Mem) (extra : Reg→Word) (J : Inputs) (gp : GeneralPosition J.points) (dis : exclusive J)
    (xs : Bool→List Cell) (roots : Bool→ℕ) (threads : ∀i,Thread s.heap (roots i) (xs i))
    (pts : ∀i,(xs i).map Cell.point=UpperChain (J.side i).toFinset) (hdr : ∀i,s.reg (header i)=.ptr (roots i))
    (nil_ : s.reg 5=.nil) (zero : s.reg 19=.scalar 0) :
    ∃(t : Mem) (tmp : Reg→Word) (dir : ℕ) (rows : Ray→Option RayRow),createAddresses.Runs (s.extend extra) (t.extend tmp)
      (creationCost xs) (s.size+5) ∧ t.size≤s.size+5 ∧ dir∉s.heap.keys ∧ Correct J rows ∧ Table t.heap dir rows ∧
      Stamped t.heap rows ∧ Directory t.heap dir xs ∧ t.reg 38=.ptr dir ∧
      (∀i,∀e∈rows i,e.addr∉s.heap.keys ∧ e.addr≠dir) ∧
      (∀i j,i≠j → ∀e∈rows i,∀a∈rows j,e.addr≠a.addr) ∧ (∀j∈s.heap.keys,∀f,read t.heap j f=read s.heap j f) ∧
      ∀g,t.reg (header g)=.ptr (roots g) := by
  obtain ⟨u,dir,alloc,cache,port,added,unused,keep⟩ := create_directory_fields s xs roots threads hdr nil_ zero
  have absent : dir∉s.heap.keys := by
    have old_ : u.heap.erase dir=s.heap := added.erase
    rw [←old_,Finmap.keys_erase];simp
  have live {h : Storage} {i f w} (rd : read h i f=some w) : i∈h.keys := Finmap.mem_of_lookup_eq_some (fetch rd).choose_spec.1
  have private_ (g) : roots g≠dir ∧ ∀c∈xs g,c.addr≠dir ∧ c.base≠dir := by
    have far {i} (m : i∈s.heap.keys) : i≠dir := fun eq => absent (eq ▸ m)
    refine ⟨far (live (threads g).forward.1),?_⟩
    intro c mem;obtain ⟨sh,_,lk,_,_⟩ := Chain.hasPayload (threads g).cells mem
    exact ⟨far (live sh),far (Finmap.mem_of_lookup_eq_some lk)⟩
  have ext (j) (m : j∈s.heap.keys) : u.heap.lookup j=s.heap.lookup j := by
    obtain ⟨row,lk⟩ := Finmap.mem_iff.mp (Finmap.mem_keys.mp m);rw [added.lookup lk,lk]
  have oldLive {j} (m : j∈s.heap.keys) : j∈u.heap.keys := by
    obtain ⟨row,lk⟩ := Finmap.mem_iff.mp (Finmap.mem_keys.mp m);exact Finmap.mem_of_lookup_eq_some (added.lookup lk)
  have src (g) : Thread u.heap (roots g) (xs g) := thread_fields (threads g) (private_ g).1 (private_ g).2 (fun j h _ f => by simp only [FingerTree.Code.read,ext j h])
  have slots : Table u.heap dir (fun _ => none) := by
    intro i;apply unused;intro j;obtain ⟨a,b⟩ := i;obtain ⟨c,d⟩ := j;cases a <;> cases b <;> cases c <;> cases d <;> decide
  obtain ⟨t,tmp,rows,get,sz,acts,table,archived,fingers,_,_,born,distinct,_,frame_,regs⟩ := update_addresses u extra J gp dis xs roots src pts
    (fun g => (keep _ (by unfold repairSafe fingerSafe;cases g <;> decide) (by cases g <;> decide)).trans (hdr g)) dir private_ port cache
    (fun _ => none) slots (by intro i e h;contradiction) ((keep 5 (by unfold repairSafe fingerSafe;decide) (by decide)).trans nil_)
    ((keep 19 (by unfold repairSafe fingerSafe;decide) (by decide)).trans zero)
  have us : u.size=s.size+1 := added.size
  have call := Routine.seq_runs (low 5) (createDirectory.bank_runs extra alloc) get
  refine ⟨t,tmp,dir,rows,call.mono le_rfl (by omega),by omega,absent,acts,table,archived,fingers,
    (regs 38 (by decide)).trans port,?_,?_,?_,?_⟩
  · intro i e m;exact ⟨fun h => born i e m rfl (oldLive h),row_ne_dir fingers (archived i e m)⟩
  · have mem (i : Ray) : i∈allRays := by rcases i with ⟨g,b⟩;cases g <;> cases b <;> decide
    exact fun i j ne e me a ma => distinct i (mem i) j (mem j) ne e me a ma rfl rfl
  · intro j m f;have away : j≠dir := fun eq => absent (eq ▸ m)
    exact (frame_ _ (oldLive m) _ (.inl away)).trans (by simp only [FingerTree.Code.read,ext _ m])

  · intro g;exact (regs _ (by cases g <;> decide)).trans ((keep _ (by unfold repairSafe fingerSafe;cases g <;> decide) (by cases g <;> decide)).trans (hdr g))

end DCH.Merger.Physical.BridgeCode.RayScan
