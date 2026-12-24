module

public import DCH.Merger.Machine.ClippedMarkAnchors
public import DCH.Merger.Machine.ReplaceAllocatedScene
import Mathlib.Tactic

/-! Allocate marked occurrence records in public certificate rooms. A shared
coordinate reuses its book. Each new source side receives a mark and a
permanent clipped vertex slot, including when its first owner is a cut. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace.ClippedLookup
open PointerMachine FingerTree.Code BridgeCode SourceSplice Overlay SharedHandle SharedHandle.Alignment SharedHandle.Creation
open scoped Classical

def addChild (src : Reg) (f : Fin 9) (dst : Reg) : Routine R F :=
  .seq 5 (allocate dst) ((putField src f dst).code 5)

/-- Allocate a zeroed row and install it in one selected parent field. -/
theorem add_child (s : Mem) (src dst : Reg) (f : Fin 9) (distinct : src≠dst) {i : ℕ} (ptr : s.reg src=.ptr i) (live : i∈s.heap.keys) :
    ∃ (t : Mem) (j : ℕ),(addChild src f dst).Runs s t 3 (s.size+1) ∧ t.size=s.size+1 ∧
      j∉s.heap.keys ∧ t.heap.keys=insert j s.heap.keys ∧ t.reg dst=.ptr j ∧ read t.heap i f=some (.ptr j) ∧
      (∀g,read t.heap j g=some .nil) ∧
      (∀a∈s.heap.keys,∀g,a≠i ∨ g≠f → read t.heap a g=read s.heap a g) ∧
      ∀k : Reg,k≠dst → t.reg k=s.reg k := by
  let u := allocation s dst
  let j := fresh s
  have fresh_ : j∉s.heap.keys := fresh_unused s
  have away : j≠i := fun h => fresh_ (h ▸ live)
  let t : Mem := {u with heap:=setField u.heap i f (.ptr j)}
  have keys : u.heap.keys=insert j s.heap.keys := by simp [u,j,allocation,insertKeys]
  have old : i∈u.heap.keys := keys ▸ Finset.mem_insert_of_mem live
  have p : u.reg src=.ptr i := by simpa only [u,allocation,Function.update_of_ne distinct] using ptr
  have val : u.reg dst=.ptr j := by simp [u,j,allocation]
  have write : (putField src f dst : Code).exec u=some t := by simpa only [t,val] using putField_exec (v:=dst) p old
  have size : u.size=s.size+1 := by rw [Store.size,keys,Finset.card_insert_of_notMem fresh_];rfl
  have tk : t.heap.keys=insert j s.heap.keys := (set_keys ..).trans keys
  have sz : t.size=s.size+1 := by rw [Store.size,tk,Finset.card_insert_of_notMem fresh_];rfl
  have run := Routine.seq_runs 5 (allocate_runs s dst) ((putField src f dst).sound 5 write).1
  refine ⟨t,j,run.mono le_rfl (by rw [size];simp),sz,fresh_,tk,val,?_,?_,?_,?_⟩
  · exact (set_read old ..).trans (by simp)
  · intro g;rw [show read t.heap j g=read u.heap j g from read_set_other _ _ _ _ _ _ (.inl away)]
    simp [u,j,allocation,FingerTree.Code.read]
  · intro a at_ g ok
    have ne : a≠j := fun eq => fresh_ (eq ▸ at_)
    exact (read_set_other _ _ _ _ _ _ ok).trans (by simp [u,allocation,FingerTree.Code.read,←(show j=fresh s from rfl),Finmap.lookup_insert_of_ne _ ne])
  · intro k ne;exact Function.update_of_ne ne ..

def findBook : Routine R F := .seq 5 ((load 150 8 151 : Code).code 5)
  (.branch (.equal 151 5) (addChild 150 8 151) (.skip R F))

theorem find_book (s : Mem) (i : ℕ) (available : Option ℕ) (ptr : s.reg 150=.ptr i) (nil_ : s.reg 5=.nil)
    (root : read s.heap i 8=some (name available)) (resident : ∀b∈available,b∈s.heap.keys) :
    ∃ (u : Mem) (book : ℕ),findBook.Runs s u 6 (s.size+1) ∧
      u.size=s.size+(if available.isNone then 1 else 0) ∧ s.heap.keys⊆u.heap.keys ∧ book∈u.heap.keys ∧
      u.reg 151=.ptr book ∧ read u.heap i 8=some (.ptr book) ∧
      (∀a∈s.heap.keys,∀g,a≠i ∨ g≠8 → read u.heap a g=read s.heap a g) ∧
      (∀j : Reg,j≠151 → u.reg j=s.reg j) ∧
      (∀b∈available,book=b) ∧ (available=none → book∉s.heap.keys) ∧ (available=none → ∀f,read u.heap book f=some .nil) := by
  let a := s.put 151 (name available)
  have read_ : (load 150 8 151 : Code).exec s=some a := read_exec ptr root
  have get := ((load 150 8 151 : Code).sound 5 read_).1
  have saved (j : Reg) (ne : j≠151) : a.reg j=s.reg j := Function.update_of_ne ne ..
  cases available with
  | none =>
    have test : (Comparison.equal 151 5).target a=some true := by simp [Comparison.target,a,Store.put,Function.update,name,nil_]
    obtain ⟨u,book,run,sz,unused,keys,port,field,empty,keep,regs⟩ := add_child a 150 151 8 (by decide) ptr (Retained.read_live root)
    have full := Routine.seq_runs 5 get (Routine.branch_runs (Q:=Routine.skip R F) test run)
    exact ⟨u,book,full.mono (by decide) (by change max s.size (max s.size (s.size+1))≤s.size+1;omega),sz,fun _ h => keys ▸ Finset.mem_insert_of_mem h,
      keys ▸ Finset.mem_insert_self ..,port,field,keep,fun j ne => (regs j ne).trans (saved j ne),by simp,fun _ => unused,fun _ => empty⟩
  | some b =>
    have test : (Comparison.equal 151 5).target a=some false := by simp [Comparison.target,a,Store.put,Function.update,name,nil_]
    have full := Routine.seq_runs 5 get (Routine.branch_runs (P:=addChild 150 8 151) test (Routine.skip_runs a))
    exact ⟨a,b,full.mono (by decide) (by change max s.size (max s.size s.size)≤s.size+1;omega),rfl,fun _ h => h,resident b rfl,by simp [a,Store.put,name],root,
      fun _ _ _ _ => rfl,saved,by simp,by simp,by simp⟩

def attachMark (d : Bool) : Routine R F :=
  .seq 5 findBook <| .seq 5 (addChild 151 (sourceField d) 152) (addChild 152 2 153)

/-- Installation keeps the other source's navigation at a shared coordinate
and preserves every field of both old public source shells. -/
theorem attach_mark (s : Mem) (d : Bool) (room : ℕ) (prior : Option ℕ) (arg : s.reg 150=.ptr room) (nul : s.reg 5=.nil)
    (field : read s.heap room 8=some (name prior)) (old : ∀b∈prior,b∈s.heap.keys)
    (empty : ∀b∈prior,read s.heap b (sourceField d)=some .nil) :
    ∃ (u : Mem) (book mark direct : ℕ),(attachMark d).Runs s u 14 (s.size+3) ∧
      u.size=s.size+(if prior.isNone then 3 else 2) ∧ s.heap.keys⊆u.heap.keys ∧ mark∉s.heap.keys ∧ direct∉s.heap.keys ∧
      read u.heap room 8=some (.ptr book) ∧ read u.heap book (sourceField d)=some (.ptr mark) ∧ read u.heap mark 2=some (.ptr direct) ∧
      (∀i∈s.heap.keys,∀f,(i≠room ∨ f≠8) → (i≠book ∨ f≠sourceField d) → read u.heap i f=read s.heap i f) ∧
      (∀f,read u.heap direct f=some .nil) ∧ (∀b∈prior,b=book) ∧ (prior=none → book∉s.heap.keys) ∧ book≠mark ∧
      (∀i : Reg,i∉([151,152,153] : List Reg) → u.reg i=s.reg i) := by
  obtain ⟨a,book,first,size,subs,live,at_,root,keep,regs,id,fresh_,new_⟩ := find_book s room prior arg nul field old
  have sf : sourceField d≠8 := by cases d <;> decide
  have slot : read a.heap book (sourceField d)=some .nil := by
    cases h : prior with
    | none => exact new_ h _
    | some b =>
      have hit := id b h
      exact hit ▸ (keep b (old b h) _ (.inr sf)).trans (empty b h)
  obtain ⟨b,mark,second,n₂,fresh₂,key₂,ptr₂,offset,_,k₂,r₂⟩ := add_child a 151 152 (sourceField d) (by decide) at_ (Retained.read_live slot)
  have m : mark∈b.heap.keys := key₂ ▸ Finset.mem_insert_self ..
  obtain ⟨u,direct,third,n₃,fresh₃,key₃,_,proj,blank,k₃,r₃⟩ := add_child b 152 153 2 (by decide) ptr₂ m
  have ab : a.heap.keys⊆b.heap.keys := fun _ h => key₂ ▸ Finset.mem_insert_of_mem h
  have bu : b.heap.keys⊆u.heap.keys := fun _ h => key₃ ▸ Finset.mem_insert_of_mem h
  have roomLive : room∈a.heap.keys := Retained.read_live root
  have freshB : book≠mark := fun e => fresh₂ (e ▸ live)
  have trace := Routine.seq_runs 5 first (Routine.seq_runs 5 second third)
  refine ⟨u,book,mark,direct,trace.mono (by decide) ?_,?_,fun _ h => bu (ab (subs h)),fun h => fresh₂ (subs h),fun h => fresh₃ (ab (subs h)),?_,
    (k₃ _ (ab live) _ (.inl freshB)).trans offset,proj,?_,blank,fun z m => (id z m).symm,fresh_,freshB,?_⟩
  · have le : a.size≤s.size+1 := by split at size <;> omega
    omega
  · split at size <;> rename_i h <;> simp [h] <;> omega
  · exact (k₃ _ (ab roomLive) _ (.inr (by decide))).trans ((k₂ _ roomLive _ (.inr sf.symm)).trans root)
  · intro i old_ f sr sb
    have sep : i≠mark := fun h => fresh₂ (h ▸ subs old_)
    exact (k₃ _ (ab (subs old_)) _ (.inl sep)).trans ((k₂ _ (subs old_) _ sb).trans (keep i old_ f sr))
  · intro j safe
    simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at safe
    exact (r₃ _ safe.2.2).trans ((r₂ _ safe.2.1).trans (regs _ safe.1))

def fetchRoom : Code := .seq (load 157 2 150) (load 150 7 150)
def attachOccurrence (d : Bool) : Routine R F := .seq 5 (fetchRoom.code 5) (attachMark d)

structure Vacant (h : Storage) (c : Cell) (base room : ℕ) (next : Word) : Prop where
  shell : read h c.addr 2=some (.ptr base)
  root : read h base 7=some (.ptr room)
  blank : read h room 8=some .nil
  point : HasPayload h c
  next : read h c.addr 1=some next

theorem attach_vacant_occurrence (s : Mem) (d : Bool) (c : Cell) (base i : ℕ) (next : Word)
    (rows : Vacant s.heap c base i next) (current : s.reg 157=.ptr c.addr) (nil_ : s.reg 5=.nil) :
    ∃ (u : Mem) (q : Occurrence) (direct : ℕ),(attachOccurrence d).Runs s u 18 (s.size+3) ∧
      u.size=s.size+3 ∧ s.heap.keys⊆u.heap.keys ∧ q.shell=c ∧ q.handle=base ∧ q.room=i ∧ q.Stored d u.heap next ∧
      read u.heap q.record 2=some (.ptr direct) ∧ q.vertex=direct ∧ direct∈u.heap.keys ∧ q.book∉s.heap.keys ∧ q.record∉s.heap.keys ∧ direct∉s.heap.keys ∧ q.book≠q.record ∧
      (∀j∈s.heap.keys,∀f,j≠q.room ∨ f≠8 → read u.heap j f=read s.heap j f) ∧
      (∀j : Reg,j∉([150,151,152,153] : List Reg) → u.reg j=s.reg j) := by
  obtain ⟨shell,root,vacant,⟨point,row,lookup,x,y⟩,next_⟩ := rows
  let a := s.put 150 (.ptr base)
  let b := a.put 150 (.ptr i)
  have pointTo : (load 157 2 150 : Code).exec s=some a := read_exec current shell
  have locateRoom : (load 150 7 150 : Code).exec a=some b := read_exec rfl root
  have route : fetchRoom.exec s=some b := by simp only [fetchRoom,Script.exec,pointTo,Option.bind_some,locateRoom]
  obtain ⟨u,book,rec,direct,run,sz,subs,newRec,newPoint,top,slot,proj,keep,blank,_,unused,apart,regs⟩ :=
    attach_mark b d i none rfl nil_ vacant (by simp) (by simp)
  let q : Occurrence := ⟨c,base,i,book,rec,direct⟩
  have frame (a : ℕ) (m : a∈s.heap.keys) (f : Fin 9) (safe : a≠i ∨ f≠8) : read u.heap a f=read s.heap a f :=
    keep a m f safe (.inl (fun eq => unused rfl (eq ▸ m)))
  have rd {j f w} (safe : f≠8) (read_ : read s.heap j f=some w) : read u.heap j f=some w :=
    (frame j (Retained.read_live read_) f (.inr safe)).trans read_
  have stored : q.Stored d u.heap next :=
    ⟨rd (by decide) point,rd (by decide) (by simp [q,FingerTree.Code.read,lookup,x]),rd (by decide) (by simp [q,FingerTree.Code.read,lookup,y]),
      rd (by decide) shell,rd (by decide) root,top,slot,rd (by decide) next_,Retained.read_live proj⟩
  have full := Routine.seq_runs 5 (fetchRoom.sound 5 route).1 run
  refine ⟨u,q,direct,full.mono (by decide) (by change max s.size (s.size+3)≤s.size+3;omega),sz,subs,rfl,rfl,rfl,stored,proj,rfl,Retained.read_live (blank 0),unused rfl,newRec,newPoint,apart,frame,?_⟩
  intro k safe
  simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at safe
  have kept := regs k (by simpa only [List.mem_cons,List.not_mem_nil,or_false,not_or] using safe.2)
  simpa only [a,b,Store.put,Function.update_of_ne safe.1] using kept

variable {was : Storage} {s t : Mem} {I : Inputs} {d : Bool} {p : Point} {L : List Point} {dir l r : ℕ}
  {A B : List Cell} {es : List Item} {xs : List Cell} {slots : Bool→Point→Bool→Option ℕ}
  {post : SplicePost was t I d p L dir l r A B es xs slots} {room room' : Point→Bool→ℕ}

/-- At an actual fresh shell after bridge room initialization, allocate its
three private navigation rows and derive all reads needed by the mark scan. -/
theorem attach_fresh_occurrence (entry : BridgeEntry post room s room')
    (c : Cell) (pre tail : List Cell) (cut : post.chain d=pre++c::tail)
    (fresh_ : c.point∉(A++B).map Cell.point) (current : s.reg 157=.ptr c.addr) :
    ∃ (u : Mem) (q : Occurrence) (direct : ℕ),(attachOccurrence d).Runs s u 18 (s.size+3) ∧
      u.size=s.size+3 ∧ s.heap.keys⊆u.heap.keys ∧ q.shell=c ∧ q.handle=post.loc c.point ∧ q.room=room' c.point true ∧ q.Stored d u.heap (head tail) ∧
      read u.heap q.record 2=some (.ptr direct) ∧ q.vertex=direct ∧ direct∈u.heap.keys ∧ q.book∉s.heap.keys ∧ q.record∉s.heap.keys ∧ direct∉s.heap.keys ∧ q.book≠q.record ∧
      (∀i∈s.heap.keys,∀f,i≠q.room ∨ f≠8 → read u.heap i f=read s.heap i f) ∧
      (∀i : Reg,i∉([150,151,152,153] : List Reg) → u.reg i=s.reg i) := by
  have inside : c∈post.chain d := cut ▸ List.mem_append_right _ List.mem_cons_self
  have member : c.point∈(post.chain false++post.chain true).map Cell.point := List.mem_map_of_mem (by
    cases d <;> first | exact List.mem_append_left _ inside | exact List.mem_append_right _ inside)
  let i := room' c.point true
  let base := post.loc c.point
  have root : read s.heap base 7=some (.ptr i) := (entry.scene.slots d c inside).first
  have shell := entry.scene.back d c inside
  have vacant := (entry.newRooms c.point member fresh_).2 8 (by decide)
  have nil_ := (entry.ports 5 (by decide)).trans post.ports.2.2.2.2.2.2.2.2.2.1
  have thread := entry.scene.sources d
  have next : read s.heap c.addr 1=some (head tail) := by
    have fw := thread.forward.2
    rw [cut,List.map_append,List.map_cons] at fw
    have fwd := ((links_append _ _ .nil).mp fw).2.1
    simpa only [show nextAt (tail.map Cell.addr) .nil=head tail by cases tail <;> rfl] using fwd
  exact attach_vacant_occurrence s d c base i _ ⟨shell,root,vacant,Chain.hasPayload thread.cells inside,next⟩ current nil_

end DCH.Merger.Physical.PaperReplace.ClippedLookup
