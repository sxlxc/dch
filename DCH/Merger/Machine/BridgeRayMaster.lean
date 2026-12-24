module

public import DCH.Merger.Machine.BridgeRayTableCall
public import DCH.Merger.Machine.SharedHandle

/-! A resident source directory stores the ray table in field zero.
Creation installs it once. Replacement reloads it through the canonical
left source header in two reads, without saving a register between calls. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.BridgeCode.RayScan
open PointerMachine FingerTree.Code SourceSplice Capture

def attach : Code := .seq (load 16 2 30) (putField 30 0 38)
def reopen : Code := .seq (load 16 2 38) (load 38 0 38)

theorem reopen_run (s : Mem) {hdr master dir : ℕ} (port : s.reg 16=.ptr hdr)
    (parent : read s.heap hdr 2=some (.ptr master)) (at_ : read s.heap master 0=some (.ptr dir)) :
    reopen.exec s=some (s.put 38 (.ptr dir)) := by
  let u := s.put 38 (.ptr master)
  have one : (load 16 2 38 : Code).exec s=some u := read_exec port parent
  have two : (load 38 0 38 : Code).exec u=some (u.put 38 (.ptr dir)) := read_exec rfl at_
  simp only [reopen,Script.exec,one,Option.bind_some,two];rw [put_twice]

def createResident : Routine (R+R) F := .seq (low 5) createAddresses ((attach.code 5).bank R)

theorem create_resident (s : Mem) (extra : Reg→Word) (J : Inputs) (gp : GeneralPosition J.points) (dis : exclusive J)
    (xs : Bool→List Cell) (roots : Bool→ℕ) (threads : ∀i,Thread s.heap (roots i) (xs i))
    (pts : ∀i,(xs i).map Cell.point=UpperChain (J.side i).toFinset) (hdr : ∀i,s.reg (header i)=.ptr (roots i))
    (master : ℕ) (original : SharedHandle.Directory s.heap master roots) (nil_ : s.reg 5=.nil) (zero : s.reg 19=.scalar 0) :
    ∃(t : Mem) (tmp : Reg→Word) (dir : ℕ) (rows : Ray→Option RayRow),createResident.Runs (s.extend extra) (t.extend tmp)
      (creationCost xs+attach.cost+1) (s.size+5) ∧ t.size≤s.size+5 ∧ dir∉s.heap.keys ∧ Correct J rows ∧
      Table t.heap dir rows ∧ Stamped t.heap rows ∧ Directory t.heap dir xs ∧ SharedHandle.Directory t.heap master roots ∧
      read t.heap master 0=some (.ptr dir) ∧ (∀i,∀e∈rows i,e.addr∉s.heap.keys ∧ e.addr≠dir) ∧
      (∀i j,i≠j → ∀e∈rows i,∀a∈rows j,e.addr≠a.addr) ∧
      ∀j∈s.heap.keys,∀f,j≠master ∨ f≠0 → read t.heap j f=read s.heap j f := by
  obtain ⟨u,tmp,dir,rows,call,sz,fresh_,correct,tab,stamp,cache,port,ev,distinct,frame_,roots_⟩ :=
    create_addresses s extra J gp dis xs roots threads pts hdr nil_ zero
  have live {h : Storage} {i f w} (rd : read h i f=some w) : i∈h.keys := Finmap.mem_of_lookup_eq_some (fetch rd).choose_spec.1
  have key := live (original.header false)
  have preserved {i f w} (rd : read s.heap i f=some w) : read u.heap i f=some w := (frame_ i (live rd) f).trans rd
  have um := live (preserved (original.header false))
  let v := u.put 30 (.ptr master)
  let t : Mem := {v with heap:=setField u.heap master 0 (.ptr dir)}
  have first_ : (load 16 2 30 : Code).exec u=some v := read_exec (roots_ false) (preserved (original.parent false))
  have second_ : (putField 30 0 38 : Code).exec v=some t := by
    have h := putField_exec (s:=v) (b:=30) (v:=38) (f:=0) (a:=master) rfl um
    simpa only [t,show v.heap=u.heap from rfl,show v.reg 38=.ptr dir from port] using h
  have write : attach.exec u=some t := by simp [attach,Script.exec,first_,second_]
  have other (j f) (ok : j≠master ∨ f≠0) : read t.heap j f=read u.heap j f := by
    change read (setField u.heap master 0 (.ptr dir)) j f=_
    rw [set_read um];rcases ok with n|n <;> simp [n]
  have dirNe : dir≠master := fun eq => fresh_ (eq ▸ key)
  have joined := Routine.seq_runs (low 5) call ((attach.code 5).bank_runs tmp (Script.sound _ 5 write).1)
  have size : t.size=u.size := by change (setField u.heap master 0 (.ptr dir)).keys.card=_;rw [set_keys];rfl
  refine ⟨t,tmp,dir,rows,joined.mono (by omega) (by omega),by omega,fresh_,correct,fun i => (other dir _ (.inl dirNe)).trans (tab i),?_,
    fun i => (other dir _ (.inl dirNe)).trans (cache i),?_,?_,ev,distinct,fun j m f safe => (other j f safe).trans (frame_ j m f)⟩
  · intro i e m;obtain ⟨v,data,x,y,d⟩ := stamp i e m
    have private_ : e.addr≠master := fun eq => (ev i e m).1 (eq ▸ key)
    exact ⟨v,data,(other _ _ (.inl private_)).trans x,(other _ _ (.inl private_)).trans y,(other _ _ (.inl private_)).trans d⟩
  · exact ⟨fun g => (other _ _ (.inr (by cases g <;> decide))).trans (preserved (original.header g)),
      fun g => (other _ _ (.inr (by decide))).trans (preserved (original.parent g))⟩
  · change read (setField u.heap master 0 (.ptr dir)) master 0=_;simp [set_read um]

end DCH.Merger.Physical.BridgeCode.RayScan
