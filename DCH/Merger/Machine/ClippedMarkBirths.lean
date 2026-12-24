module

public import DCH.Merger.Machine.ClippedMarkAllocate
import Mathlib.Tactic

/-! Allocate clipped navigation for a whole replacement packet by following
the new source thread once. Only the fresh outgoing rooms' book fields
are modified. Every resulting marked address is distinct and ready for
the numerical ownership pass. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace.ClippedLookup
open PointerMachine FingerTree.Code BridgeCode SourceSplice Overlay SharedHandle SharedHandle.Alignment SharedHandle.Creation
open scoped Classical

def birthsNext : Code := .seq (load 157 1 157) verifyEnd
def birthsStep (d : Bool) : Routine R F := .seq 5 (attachOccurrence d) (birthsNext.code 5)
def birthsLoop (d : Bool) : Routine R F := .repeatWhile continue_ 5 (birthsStep d)
def birthsInit : Code := .seq (assign (.copy 8 158)) <| .seq
  (.branch (.equal 29 5) (assign (.copy 8 157)) (assign (.copy 29 157))) verifyEnd
def births (d : Bool) : Routine R F := .seq 5 (birthsInit.code 5) (birthsLoop d)
def birthScratch : List Reg := [150,151,152,153,157,158,169]

def Vacancies (h : Storage) (loc room : Point→ℕ) (stop : Word) : List Cell→Prop
  | [] => True
  | z::zs => Vacant h z (loc z.point) (room z.point) (Rooms.firstAt stop zs) ∧ Vacancies h loc room stop zs

def Frame (h k : Storage) (rooms : List ℕ) : Prop :=
  h.keys⊆k.keys ∧ ∀i∈h.keys,∀f,i∉rooms ∨ f≠8 → read k i f=read h i f

theorem Frame.read {h k rooms} (s : Frame h k rooms) {i f w} (safe : i∉rooms ∨ f≠8) (r : read h i f=some w) :
    read k i f=some w := (s.2 i (Retained.read_live r) f safe).trans r

theorem Vacant.copy {h k rooms c i r w} (q : Vacant h c i r w) (frame : Frame h k rooms) (off : r∉rooms) :
    Vacant k c i r w := by
  obtain ⟨sh,root,blank,⟨pt,pay⟩,next⟩ := q
  refine ⟨frame.read (.inr (by decide)) sh,frame.read (.inr (by decide)) root,frame.read (.inl off) blank,
    ⟨frame.read (.inr (by decide)) pt,base_copy pay ?_⟩,frame.read (.inr (by decide)) next⟩
  intro f hf;obtain ⟨row,lk,_,_⟩ := pay
  exact frame.2 _ (Finmap.mem_of_lookup_eq_some lk) _ (.inr (by rcases hf with rfl|rfl <;> decide))

theorem Vacancies.copy {h k rooms loc room stop zs} (old : Vacancies h loc room stop zs) (frame : Frame h k rooms)
    (off : ∀z∈zs,room z.point∉rooms) : Vacancies k loc room stop zs := by
  induction zs with
  | nil => trivial
  | cons c cs ih => exact ⟨old.1.copy frame (off _ List.mem_cons_self),ih old.2 (fun q m => off q (.tail _ m))⟩

theorem Occurrence.Stored.framed {h k rooms d q w} (s : Occurrence.Stored q d h w) (frame : Frame h k rooms) (away : q.room∉rooms) :
    q.Stored d k w := by
  exact ⟨frame.read (.inr (by decide)) s.base,frame.read (.inr (by decide)) s.x,frame.read (.inr (by decide)) s.y,
    frame.read (.inr (by decide)) s.handle,frame.read (.inr (by decide)) s.room,frame.read (.inl away) s.book,
    frame.read (.inr (by cases d <;> decide)) s.offset,frame.read (.inr (by decide)) s.next,frame.1 s.record⟩

def roomList (room : Point→ℕ) (zs : List Cell) := zs.map (fun z => room z.point)

/-- The postcondition provides the mark scan's physical stream and the
permanent uncut pointer of every record. Neither is an input. -/
theorem births_loop (s : Mem) (d : Bool) (loc room : Point→ℕ) (zs : List Cell) (stop : Word)
    (plan : Vacancies s.heap loc room stop zs) (nd : (roomList room zs).Nodup)
    (ptr : s.reg 157=Rooms.firstAt stop zs) (end_ : s.reg 158=stop) (flag : activeFlag s)
    (apart : ∀z∈zs,Word.ptr z.addr≠stop) (nil_ : s.reg 5=.nil) (zero : s.reg 19=.scalar 0) :
    ∃ (t : Mem) (ks : List Occurrence),(birthsLoop d).Runs s t (27*zs.length+1) (s.size+3*zs.length) ∧
      t.size=s.size+3*zs.length ∧ ks.map Occurrence.shell=zs ∧ Stream d t.heap stop ks ∧
      Frame s.heap t.heap (roomList room zs) ∧ (ks.map Occurrence.record).Nodup ∧ (ks.map Occurrence.vertex).Nodup ∧
      (∀q∈ks,q.handle=loc q.shell.point ∧ q.room=room q.shell.point ∧ q.book∉ks.map Occurrence.record ∧ q.record∉s.heap.keys ∧ q.book∉s.heap.keys ∧ q.vertex∉s.heap.keys ∧ q.vertex∈t.heap.keys ∧ read t.heap q.record 2=some (.ptr q.vertex)) ∧
      ∀j : Reg,j∉birthScratch → t.reg j=s.reg j := by
  induction zs generalizing s with
  | nil =>
    have off : continue_.target s=some false := by
      change s.reg 157=stop at ptr
      simp only [activeFlag,ptr,end_,ite_true] at flag
      norm_num [continue_,Comparison.target,zero,flag]
    exact ⟨s,[],by simpa [birthsLoop] using (Routine.while_done (reg:=5) (body:=birthsStep d) off),by simp,rfl,trivial,
      ⟨fun _ h => h,fun _ _ _ _ => rfl⟩,by simp,by simp,by simp,fun _ _ => rfl⟩
  | cons z zs ih =>
    obtain ⟨outside,uniq⟩ := List.nodup_cons.mp nd
    have at_ : s.reg 157=.ptr z.addr := ptr
    have on : continue_.target s=some true := by
      simp only [activeFlag,at_,end_,apart z List.mem_cons_self,ite_false] at flag
      norm_num [continue_,Comparison.target,zero,flag]
    obtain ⟨u,q,j,install,size,subset_,sh,hd,rm,stored,proj,vertex,liveVertex,unBook,unRec,unVertex,bookMark,keep,regs⟩ :=
      attach_vacant_occurrence s d z _ _ _ plan.1 at_ nil_
    let next := Rooms.firstAt stop zs
    let a := u.put 157 next
    let b := a.put 169 (.scalar (if a.reg 157=a.reg 158 then 0 else 1))
    have ink : u.reg 157=.ptr q.shell.addr := sh ▸ (regs 157 (by decide)).trans at_
    have move : (load 157 1 157 : Code).exec u=some a := read_exec ink stored.next
    have test : birthsNext.exec u=some b := by simp only [birthsNext,Script.exec,move,Option.bind_some];exact verify_end a
    have step := Routine.seq_runs 5 install (birthsNext.sound 5 test).1
    have stable (i : Reg) (ne : i∉birthScratch) : b.reg i=s.reg i := by
      simp only [birthScratch,List.mem_cons,List.not_mem_nil,or_false,not_or] at ne
      have keepReg := regs i (by simp only [List.mem_cons,List.not_mem_nil,or_false,not_or];tauto)
      simpa only [b,a,Store.put,Function.update_of_ne ne.2.2.2.2.1,Function.update_of_ne ne.2.2.2.2.2.2] using keepReg
    have single : Frame s.heap b.heap [room z.point] := ⟨subset_,fun i mem f h => keep i mem f
      (h.imp_left (fun off e => off (by simpa only [List.mem_singleton] using e.trans rm)))⟩
    have later := plan.2.copy single (fun x m => by
      simp only [List.mem_singleton];intro eq;apply outside;exact List.mem_map.mpr ⟨x,m,eq⟩)
    obtain ⟨t,ks,walk,sz,shells,path,frame,dis,ud,new_,hold⟩ := ih b later uniq rfl
      (show b.reg 158=stop from (regs 158 (by decide)).trans end_) rfl (fun x m => apart x (.tail _ m))
      ((stable 5 (by decide)).trans nil_) ((stable 19 (by decide)).trans zero)
    have oldTail : q.room∉roomList room zs := rm ▸ outside
    have kept := stored.framed frame oldTail
    have headEq : rowWord ks stop=Rooms.firstAt stop zs := by
      rw [←shells];cases ks <;> rfl
    have recLive : q.record∈b.heap.keys := stored.record
    have freshRec : q.record∉ks.map Occurrence.record := by
      rintro hit;obtain ⟨x,m,e⟩ := List.mem_map.mp hit;exact (new_ x m).2.2.2.1 (e ▸ recLive)
    have freshVertex : q.vertex∉ks.map Occurrence.vertex := by
      rintro hit;obtain ⟨x,m,e⟩ := List.mem_map.mp hit
      exact (new_ x m).2.2.2.2.2.1 (e ▸ vertex ▸ liveVertex)
    have bsize : b.size=u.size := rfl
    refine ⟨t,q::ks,(Routine.while_step on step walk).mono ?_ ?_,?_,by simp [sh,shells],⟨headEq ▸ kept,path⟩,
      ⟨fun _ h => frame.1 (subset_ h),?_⟩,List.nodup_cons.mpr ⟨freshRec,dis⟩,List.nodup_cons.mpr ⟨freshVertex,ud⟩,?_,fun i m => (hold i m).trans (stable i m)⟩
    · change 1+(18+1+birthsNext.cost)+1+(27*zs.length+1)≤27*(zs.length+1)+1
      change 1+(18+1+4)+1+(27*zs.length+1)≤_;omega
    · simp only [List.length_cons]
      omega
    · simp only [List.length_cons];omega
    · intro i mem f safe
      simp only [roomList,List.map_cons,List.mem_cons,not_or] at safe
      exact (frame.2 i (subset_ mem) f (safe.imp_left And.right)).trans (single.2 i mem f (safe.imp_left (fun h => (List.mem_singleton.not.mpr h.1))))
    · intro x m;rcases List.mem_cons.mp m with rfl|hit
      · refine ⟨sh ▸ hd,sh ▸ rm,?_,unRec,unBook,vertex ▸ unVertex,frame.1 (vertex ▸ liveVertex),vertex ▸ frame.read (.inr (by decide)) proj⟩
        simp only [List.map_cons,List.mem_cons,not_or];refine ⟨bookMark,?_⟩
        rintro h;obtain ⟨v,m,e⟩ := List.mem_map.mp h
        exact (new_ v m).2.2.2.1 (e ▸ Retained.read_live stored.offset)
      · obtain ⟨hd,rm,bsep,nr,nb,nv,p⟩ := new_ x hit
        exact ⟨hd,rm,by simpa only [List.map_cons,List.mem_cons,not_or] using And.intro (fun (eq : x.book=q.record) => nb (eq ▸ recLive)) bsep,fun y => nr (subset_ y),fun y => nb (subset_ y),fun y => nv (subset_ y),p⟩

def opened (s : Mem) (stop : Word) (xs : List Cell) : Mem :=
  let b := (s.put 158 stop).put 157 (Rooms.firstAt stop xs)
  b.put 169 (.scalar (if b.reg 157=b.reg 158 then 0 else 1))

theorem opened_frame (s : Mem) (stop : Word) (xs : List Cell) (j : Reg) (safe : j∉birthScratch) :
    (opened s stop xs).reg j=s.reg j := by
  simp only [birthScratch,List.mem_cons,List.not_mem_nil,or_false,not_or] at safe
  simp only [opened,Store.put,Function.update_of_ne safe.2.2.2.2.1,
    Function.update_of_ne safe.2.2.2.2.2.1,Function.update_of_ne safe.2.2.2.2.2.2]

theorem births_init (s : Mem) (xs : List Cell) (stop : Word) (arg : s.reg 29=head xs)
    (end_ : s.reg 8=stop) (nul : s.reg 5=.nil) : birthsInit.exec s=some (opened s stop xs) := by
  let a := s.put 158 stop
  let b := a.put 157 (Rooms.firstAt stop xs)
  let c := b.put 169 (.scalar (if b.reg 157=b.reg 158 then 0 else 1))
  have copy : (assign (.copy 8 158) : Code).exec s=some a := by simp [assign,Script.exec,Atom.exec,Assignment.eval,a,end_]
  have start : (Script.branch (.equal 29 5) (assign (.copy 8 157)) (assign (.copy 29 157)) : Code).exec a=some b := by
    cases hx : xs <;> simp [a,b,Script.exec,Comparison.target,Store.put,Function.update,arg,nul,hx,head,Rooms.firstAt,assign,Atom.exec,Assignment.eval,end_]
  change birthsInit.exec s=some c
  change (((assign (.copy 8 158) : Code).exec s).bind _) = _
  rw [copy,Option.bind_some]
  change (((Script.branch (.equal 29 5) (assign (.copy 8 157)) (assign (.copy 29 157)) : Code).exec a).bind _) = _
  rw [start,Option.bind_some];exact verify_end b

private theorem vacancies_of {h loc room stop cs} (links : Links h 1 (cs.map Cell.addr) stop)
    (stored : ∀c∈cs,read h c.addr 2=some (.ptr (loc c.point)) ∧ read h (loc c.point) 7=some (.ptr (room c.point)) ∧
      read h (room c.point) 8=some .nil ∧ HasPayload h c) : Vacancies h loc room stop cs := by
  induction cs with
  | nil => trivial
  | cons c cs ih =>
    obtain ⟨a,b,e,f⟩ := stored c List.mem_cons_self
    have next : nextAt (cs.map Cell.addr) stop=Rooms.firstAt stop cs := by cases cs <;> rfl
    exact ⟨⟨a,b,e,f,next ▸ links.1⟩,ih links.2 (fun z m => stored z (.tail _ m))⟩

variable {was : Storage} {s t : Mem} {I : Inputs} {d : Bool} {p : Point} {L : List Point} {dir l r : ℕ}
  {A B : List Cell} {es : List Item} {xs : List Cell} {slots : Bool→Point→Bool→Option ℕ}
  {post : SplicePost was t I d p L dir l r A B es xs slots} {room room' : Point→Bool→ℕ}

theorem stop_apart (post : SplicePost was t I d p L dir l r A B es xs slots) (entry : BridgeEntry post room s room') :
    ∀q∈xs,Word.ptr q.addr≠word post.guards.after_.head? := by
  let before := post.guards.before
  let tail := post.guards.after_
  let stop := word tail.head?
  have shape : post.chain d=before++xs++tail := by simp [SplicePost.chain,Capture.patched,before,tail]
  have thread := entry.scene.sources d
  have shells := thread.unique
  rw [shape,List.map_append,List.map_append] at shells
  have off (q) (hq : q∈xs) : Word.ptr q.addr≠stop := by
    cases end_ : tail with
    | nil => simp [stop,end_,word]
    | cons z zs =>
      have sep := (List.nodup_append.mp (List.nodup_cons.mp shells).2).2.2
      have no := sep _ (List.mem_append_right _ (List.mem_map_of_mem (f:=Cell.addr) hq)) z.addr (by simp [end_])
      simpa [stop,end_,word] using no
  exact off

/-- A complete initialization pass, from the bounded new-room traversal of
the actual exclusive source splice. The packet, its endpoints, and its
fresh navigation addresses are all recovered from the machine state. -/
theorem births_packet (entry : BridgeEntry post room s room') {regs : Fin 10→Word}
    (old : Ready ⟨regs,was⟩ I dir l r A B es) :
    let stop := word post.guards.after_.head?
    ∃ (u : Mem) (ks : List Occurrence),(births d).Runs s u (27*L.length+10) (s.size+3*L.length) ∧
      u.size=s.size+3*L.length ∧ ks.map Occurrence.shell=xs ∧ Stream d u.heap stop ks ∧
      Frame s.heap u.heap (roomList (fun z => room' z true) xs) ∧ (ks.map Occurrence.record).Nodup ∧ (ks.map Occurrence.vertex).Nodup ∧
      (∀q∈ks,q.handle=post.loc q.shell.point ∧ q.room=room' q.shell.point true ∧ q.book∉ks.map Occurrence.record ∧ q.record∉s.heap.keys ∧ q.book∉s.heap.keys ∧ q.vertex∉s.heap.keys ∧ q.vertex∈u.heap.keys ∧ read u.heap q.record 2=some (.ptr q.vertex)) ∧
      ∀j : Reg,j∉birthScratch → u.reg j=s.reg j := by
  let before := post.guards.before
  let tail := post.guards.after_
  let stop := word tail.head?
  have shape : post.chain d=before++xs++tail := by simp [SplicePost.chain,Capture.patched,before,tail]
  have thread := entry.scene.sources d
  have member {c : Cell} (m : c∈xs) : c∈post.chain d := shape ▸ List.mem_append_left _ (List.mem_append_right _ m)
  have both {c : Cell} (m : c∈xs) : c.point∈(post.chain false++post.chain true).map Cell.point :=
    List.mem_map_of_mem (by cases d <;> first | exact List.mem_append_left _ (member m) | exact List.mem_append_right _ (member m))
  have notOld {c : Cell} (inside : c∈xs) : c.point∉(A++B).map Cell.point := by
    intro oldPoint
    have live := Retained.read_live (old.indexed.refs _ oldPoint).2.2.1
    exact (post.freshHandles c inside).1 ((post.allHandles _ oldPoint).1 ▸ live)
  have forward := thread.forward.2
  rw [shape,List.map_append,List.map_append] at forward
  have last : nextAt (tail.map Cell.addr) .nil=stop := by cases h : tail <;> simp [nextAt,stop,h,word]
  have lines := ((links_append _ _ _).mp ((links_append _ _ _).mp forward).1).2
  rw [last] at lines
  have plan := vacancies_of (loc:=post.loc) (room:=fun z => room' z true) lines (fun c m =>
    ⟨entry.scene.back d c (member m),(entry.scene.slots d c (member m)).first,
      (entry.newRooms c.point (both m) (notOld m)).2 8 (by decide),Chain.hasPayload thread.cells (member m)⟩)
  have sorted := (upperChain_increasing ((I.replace d p L).side d).toFinset).imp (fun h e => h.ne (congrArg Prod.fst e))
  rw [←entry.scene.points d,shape,List.map_append,List.map_append] at sorted
  have distinct := (List.nodup_append.mp (List.nodup_append.mp sorted).1).2.1
  have rooms : (roomList (fun z => room' z true) xs).Nodup := by
    change (xs.map ((fun z => room' z true) ∘ Cell.point)).Nodup
    rw [←List.map_map];apply distinct.map_on
    rintro x hx y hy eq
    obtain ⟨q,qm,rfl⟩ := List.mem_map.mp hx
    obtain ⟨z,zm,rfl⟩ := List.mem_map.mp hy
    exact (entry.unique _ (both qm) _ (both zm) true true eq).1
  have off := stop_apart post entry
  have end_ : s.reg 8=stop := (entry.ports 8 (by decide)).trans post.ports.2.2.2.1
  have arg : s.reg 29=head xs := (entry.ports 29 (by decide)).trans post.packetHead
  have nul := (entry.ports 5 (by decide)).trans post.ports.2.2.2.2.2.2.2.2.2.1
  have zero := (entry.ports 19 (by decide)).trans post.ports.2.2.2.2.2.2.2.2.1
  let c := opened s stop xs
  have init : birthsInit.exec s=some c := births_init s xs stop arg end_ nul
  obtain ⟨u,ks,run,sz,ids,path,frame,unique,vertices,records,keep⟩ := births_loop c d post.loc (fun z => room' z true) xs stop plan rooms rfl rfl rfl off nul zero
  have len : xs.length=L.length := by simpa only [List.length_map] using congrArg List.length post.packetPoints
  have full := Routine.seq_runs 5 (birthsInit.sound 5 init).1 run
  refine ⟨u,ks,full.mono ?_ ?_,by simpa only [len,show c.size=s.size from rfl] using sz,ids,path,frame,unique,vertices,records,?_⟩
  · change 7+1+(27*xs.length+1)≤27*L.length+10
    omega
  · change max s.size (s.size+3*xs.length)≤s.size+3*L.length;omega
  · intro j safe
    exact (keep j safe).trans (opened_frame s stop xs j safe)

end DCH.Merger.Physical.PaperReplace.ClippedLookup
