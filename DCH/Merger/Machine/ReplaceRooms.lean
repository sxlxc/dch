module

public import DCH.Merger.Machine.BridgeRoomInit
public import DCH.Merger.Machine.ReplaceReturn
public import DCH.Merger.Machine.BridgeRequestQueue

/-! Initialize the two private incidence rows at each source handle. On
the right thread, the left-owner field distinguishes shared coordinates,
whose rows have already been attached by the left scan. -/

@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace.Rooms
open PointerMachine FingerTree.Code SourceSplice BridgeCode Capture RequestQueue
open scoped Classical

structure Pair where
  handle : ℕ
  outgoing : ℕ
  incoming : ℕ

def Pair.room (p : Pair) (d : Bool) := if d then p.outgoing else p.incoming
def Pair.install (p : Pair) (h : Storage) : Storage :=
  ((setField h p.handle 7 (.ptr p.outgoing)).insert p.outgoing (initialRoom p.incoming)).insert p.incoming (fun _ => .nil)

structure Pair.Fresh (p : Pair) (h : Storage) : Prop where
  live : p.handle∈h.keys
  out_ : p.outgoing∉h.keys
  inc : p.incoming∉h.keys
  apart : p.outgoing≠p.incoming

theorem Pair.keys (p : Pair) (h : Storage) : (p.install h).keys=insert p.incoming (insert p.outgoing h.keys) := by
  simp [Pair.install,insertKeys,set_keys]

theorem Pair.read_old {p : Pair} {h : Storage} (fresh : p.Fresh h) {a : ℕ} (live : a∈h.keys)
    (f : Fin 9) (safe : a≠p.handle ∨ f≠7) : read (p.install h) a f=read h a f := by
  have out : a≠p.outgoing := fun e => fresh.out_ (e ▸ live)
  have inc : a≠p.incoming := fun e => fresh.inc (e ▸ live)
  unfold Pair.install
  simp only [FingerTree.Code.read,Finmap.lookup_insert_of_ne _ out,Finmap.lookup_insert_of_ne _ inc]
  exact SharedHandle.read_set_other _ _ _ _ _ _ safe

/-- This log records just the two physical allocations per new handle. -/
inductive Installed : Storage → Storage → List Pair → Prop
  | done (h) : Installed h h []
  | step {h k rows} (p) (fresh : p.Fresh h) (tail : Installed (p.install h) k rows) : Installed h k (p::rows)

theorem Installed.then_ {h k j xs ys} (r : Installed h k xs) (s : Installed k j ys) : Installed h j (xs++ys) := by
  induction r with
  | done => exact s
  | step p fresh _ ih => exact .step p fresh (ih s)

theorem Installed.extends {h k xs} (r : Installed h k xs) : h.keys⊆k.keys := by
  induction r with
  | done => rfl
  | step p _ tail ih => exact fun _ mem => ih (p.keys _ ▸ Finset.mem_insert_of_mem (Finset.mem_insert_of_mem mem))

theorem Installed.size {h k xs} (r : Installed h k xs) : k.keys.card=h.keys.card+2*xs.length := by
  induction r with
  | done => simp
  | @step h k rows p fresh _ ih =>
    have no : p.incoming∉insert p.outgoing h.keys := by simpa only [Finset.mem_insert,not_or] using And.intro fresh.apart.symm fresh.inc
    rw [ih,p.keys,Finset.card_insert_of_notMem no,Finset.card_insert_of_notMem fresh.out_]
    simp only [List.length_cons];omega

theorem Installed.read_old {h k xs} (r : Installed h k xs) {a : ℕ} (live : a∈h.keys)
    (f : Fin 9) (safe : a∉xs.map Pair.handle ∨ f≠7) : read k a f=read h a f := by
  induction r with
  | done => rfl
  | step p fresh _ ih =>
    have keep : a≠p.handle ∨ f≠7 := safe.imp_left (fun m eq => m (by simp [eq]))
    have rest := safe.imp_left (fun m h => m (List.mem_cons_of_mem _ h))
    exact (ih (p.keys _ ▸ Finset.mem_insert_of_mem (Finset.mem_insert_of_mem live)) rest).trans (p.read_old fresh live _ keep)

/-- Facts read on a source thread. The membership test is performed
by loading the left shell of the stable handle in the right-hand pass. -/
def firstAt (stop : Word) : List Cell → Word
  | [] => stop
  | q::_ => .ptr q.addr

def PathTo (stop : Word) (h : Storage) (loc : Point→ℕ) (left : Point→Prop) (shared : Bool) : List Cell→Prop
  | [] => True
  | q::qs => read h q.addr 1=some (firstAt stop qs) ∧ read h q.addr 2=some (.ptr (loc q.point)) ∧
    loc q.point∈h.keys ∧ (shared=true → ∃ w,read h (loc q.point) 3=some w ∧ (w=.nil ↔ ¬left q.point)) ∧
    PathTo stop h loc left shared qs

abbrev Path := PathTo .nil

@[simp] theorem firstAt_nil (xs : List Cell) : firstAt .nil xs=head xs := by cases xs <;> rfl

private theorem read_live {h : Storage} {a f w} (rd : read h a f=some w) : a∈h.keys :=
  Finmap.mem_keys.mpr (Finmap.mem_of_lookup_eq_some (fetch rd).choose_spec.1)

theorem PathTo.copy {stop h k loc left shared xs} (p : PathTo stop h loc left shared xs) {rs} (r : Installed h k rs) : PathTo stop k loc left shared xs := by
  induction xs with
  | nil => trivial
  | cons q qs ih =>
    refine ⟨(r.read_old (read_live p.1) _ (.inr (by decide))).trans p.1,
      (r.read_old (read_live p.2.1) _ (.inr (by decide))).trans p.2.1,r.extends p.2.2.1,?_,ih p.2.2.2.2⟩
    intro yes
    obtain ⟨w,hv,sel⟩ := p.2.2.2.1 yes
    exact ⟨w,(r.read_old p.2.2.1 _ (.inr (by decide))).trans hv,sel⟩

def selected (shared : Bool) (left : Point→Prop) (q : Cell) : Bool := !(shared && decide (left q.point))
def conditional (shared : Bool) : Routine R F :=
  if shared then .seq 5 ((load 0 3 34 : Code).code 5) (.branch (.equal 34 5) attachRooms (.skip R F)) else attachRooms
def openHandle (shared : Bool) : Routine R F := .seq 5 ((load 36 2 0 : Code).code 5) (conditional shared)
def testAt (last : Reg) : Code := .branch (.equal 36 last) (set 37 0) (set 37 1)
def next (last : Reg) : Code := .seq (load 36 1 36) (testAt last)
def step_ (last : Reg) (shared : Bool) : Routine R F := .seq 5 (openHandle shared) ((next last).code 5)
def loop_ (last : Reg) (shared : Bool) : Routine R F := .repeatWhile (.less 19 37) 5 (step_ last shared)
def scanTo (last : Reg) (shared : Bool) : Routine R F := .seq 5 ((testAt last).code 5) (loop_ last shared)
abbrev scan := scanTo 5

theorem testedAt (s : Mem) (last : Reg) :
    (testAt last).exec s=some (s.put 37 (.scalar (if s.reg 36=s.reg last then 0 else 1))) := by
  by_cases eq : s.reg 36=s.reg last <;> simp [testAt,Script.exec,Comparison.target,eq,BridgeCode.set,assign,Atom.exec,Assignment.eval]

def temporary (k : Reg) := k∈([0,34,35,36,37] : List Reg)

private theorem open_run (s : Mem) (shared : Bool) (loc : Point→ℕ) (left : Point→Prop) (q : Cell) {qs stop}
    (path : PathTo stop s.heap loc left shared (q::qs)) (ptr : s.reg 36=.ptr q.addr) (nul : s.reg 5=.nil) :
    ∃ t rs, (openHandle shared).Runs s t 15 (s.size+2) ∧ Installed s.heap t.heap rs ∧
      rs.map Pair.handle=(if selected shared left q then [loc q.point] else []) ∧
      t.reg 36=s.reg 36 ∧ ∀ k,¬temporary k → t.reg k=s.reg k := by
  let a := s.put 0 (.ptr (loc q.point))
  have rd : (load 36 2 0 : Code).exec s=some a := read_exec ptr path.2.1
  have one := ((load 36 2 0 : Code).sound 5 rd).1
  have reg (k : Reg) (safe : ¬temporary k) : a.reg k=s.reg k :=
    Function.update_of_ne (fun e => safe (by simp [temporary,e])) ..
  have attachAll (m : Mem) (cur : m.reg 0=.ptr (loc q.point)) (live : loc q.point∈m.heap.keys) :
      ∃ t rs,attachRooms.Runs m t (connectRooms.cost+4) (m.size+2) ∧ Installed m.heap t.heap rs ∧
        rs.map Pair.handle=[loc q.point] ∧ t.reg 36=m.reg 36 ∧ ∀ k,¬temporary k → t.reg k=m.reg k := by
    obtain ⟨t,o,i,run,fo,fi,ne,img,_,_,_,keep⟩ := attach_rooms m _ cur live
    let pair : Pair := ⟨loc q.point,o,i⟩
    refine ⟨t,[pair],run,img ▸ Installed.step pair ⟨live,fo,fi,ne⟩ (.done _),rfl,keep _ (by decide) (by decide),?_⟩
    intro k no
    exact keep k (fun eq => no (by simp [temporary,eq])) (fun eq => no (by simp [temporary,eq]))
  cases shared with
  | false =>
    obtain ⟨t,rs,run,done_,names,cur,rest⟩ := attachAll a rfl path.2.2.1
    have calls := Routine.seq_runs 5 one run
    refine ⟨t,rs,calls.mono (by decide) (by change max s.size (s.size+2)≤s.size+2;omega),done_,by simpa [selected] using names,cur,?_⟩
    exact fun k hk => (rest k hk).trans (reg k hk)
  | true =>
    obtain ⟨w,hw,accept⟩ := path.2.2.2.1 rfl
    let b := a.put 34 w
    have owner : (load 0 3 34 : Code).exec a=some b := read_exec rfl hw
    have two := ((load 0 3 34 : Code).sound 5 owner).1
    have keep (k : Reg) (safe : ¬temporary k) : b.reg k=s.reg k :=
      (Function.update_of_ne (fun eq => safe (by simp [temporary,eq])) ..).trans (reg k safe)
    by_cases hit : w=.nil
    · have test : (Comparison.equal 34 5).target b=some true := by simp [b,a,Store.put,Comparison.target,hit,nul]
      obtain ⟨t,rs,run,done_,names,cur,rest⟩ := attachAll b rfl path.2.2.1
      have full := Routine.seq_runs 5 one (Routine.seq_runs 5 two (Routine.branch_runs (Q:=Routine.skip R F) test run))
      refine ⟨t,rs,full.mono (by decide) (by change max s.size (max s.size (max s.size (s.size+2)))≤s.size+2;omega),
        done_,by simpa [selected,accept.mp hit] using names,cur,fun k sk => (rest k sk).trans (keep k sk)⟩
    · have no : left q.point := by_contra fun n => hit (accept.mpr n)
      have test : (Comparison.equal 34 5).target b=some false := by simp [b,a,Store.put,Comparison.target,hit,nul]
      have full := Routine.seq_runs 5 one (Routine.seq_runs 5 two (Routine.branch_runs (P:=attachRooms) test (Routine.skip_runs b)))
      refine ⟨b,[],full.mono (by decide) (by change max s.size (max s.size (max s.size s.size))≤s.size+2;omega),
        .done _,by simp [selected,no],rfl,keep⟩

theorem loop_runs (last : Reg) (free : ¬temporary last) (stop : Word) (s : Mem) (shared : Bool) (loc : Point→ℕ) (left : Point→Prop) (xs : List Cell)
    (path : PathTo stop s.heap loc left shared xs) (cur : s.reg 36=firstAt stop xs)
    (bound : s.reg last=stop) (apart : ∀q∈xs,(Word.ptr q.addr)≠stop) (nil_ : s.reg 5=.nil) (zero : s.reg 19=.scalar 0)
    (flag : s.reg 37=.scalar (if s.reg 36=s.reg last then 0 else 1)) :
    ∃ t rs,(loop_ last shared).Runs s t (22*xs.length+1) (s.size+2*xs.length) ∧ Installed s.heap t.heap rs ∧
      rs.map Pair.handle=(xs.filter (selected shared left)).map (fun q => loc q.point) ∧
      ∀ k,¬temporary k → t.reg k=s.reg k := by
  induction xs generalizing s with
  | nil =>
    have stop : (Comparison.less 19 37).target s=some false := by simp [cur,bound,firstAt] at flag;norm_num [Comparison.target,flag,zero]
    exact ⟨s,[],by simpa [loop_] using Routine.while_done (reg:=5) (body:=step_ last shared) stop,.done _,rfl,fun _ _ => rfl⟩
  | cons q qs ih =>
    have pos : s.reg 36=.ptr q.addr := cur
    have begin_ : (Comparison.less 19 37).target s=some true := by simp [pos,bound,apart q List.mem_cons_self] at flag;norm_num [Comparison.target,flag,zero]
    obtain ⟨u,rs,run,alloc,items,port,keep⟩ := open_run s shared loc left q path pos nil_
    have n0 := (keep 5 (by unfold temporary;decide)).trans nil_
    have z0 := (keep 19 (by unfold temporary;decide)).trans zero
    let v := u.put 36 (firstAt stop qs)
    let w := v.put 37 (.scalar (if v.reg 36=v.reg last then 0 else 1))
    have adv : (load 36 1 36 : Code).exec u=some v :=
      read_exec (port.trans pos) ((alloc.read_old (read_live path.1) 1 (.inr (by decide))).trans path.1)
    have move : (next last).exec u=some w := by simp only [next,Script.exec,adv,Option.bind_some,testedAt];rfl
    have part := Routine.seq_runs 5 run ((next last).sound 5 move).1
    obtain ⟨t,rest,after_,published,selected_,regs⟩ := ih w (PathTo.copy path.2.2.2.2 alloc) rfl
      (by simpa [w,v,Store.put,Function.update_of_ne (show last≠37 by intro e;exact free (by simp [temporary,e])),
        Function.update_of_ne (show last≠36 by intro e;exact free (by simp [temporary,e]))] using (keep last free).trans bound)
      (fun z hz => apart z (.tail _ hz)) n0 z0 (by simp [w,Store.put,Function.update_of_ne (show last≠37 by intro e;exact free (by simp [temporary,e]))])
    have full := Routine.while_step (reg:=5) begin_ part after_
    have card := congrArg List.length items
    simp only [List.length_map] at card
    have bound : rs.length≤1 := by split at card <;> simp_all
    have size : u.size=s.size+2*rs.length := alloc.size
    refine ⟨t,rs++rest,full.mono (by change 15+1+4+2+(22*qs.length+1)≤22*(qs.length+1)+1;omega)
      (by change max (max s.size (max (s.size+2) u.size)) (max u.size (u.size+2*qs.length))≤s.size+2*(qs.length+1);omega),
      alloc.then_ published,?_,?_⟩
    · rw [List.map_append,items,selected_]
      by_cases take : selected shared left q <;> simp [take]
    · intro k no
      exact (regs k no).trans ((Function.update_of_ne (fun eq => no (by simp [temporary,eq])) ..).trans
        ((Function.update_of_ne (fun eq => no (by simp [temporary,eq])) ..).trans (keep k no)))

theorem scan_to (last : Reg) (free : ¬temporary last) (stop : Word) (s : Mem) (shared : Bool) (loc : Point→ℕ) (left : Point→Prop) (xs : List Cell)
    (path : PathTo stop s.heap loc left shared xs) (cur : s.reg 36=firstAt stop xs)
    (bound : s.reg last=stop) (apart : ∀q∈xs,(Word.ptr q.addr)≠stop) (nil_ : s.reg 5=.nil) (zero : s.reg 19=.scalar 0) :
    ∃ t rs,(scanTo last shared).Runs s t (22*xs.length+4) (s.size+2*xs.length) ∧ Installed s.heap t.heap rs ∧
      rs.map Pair.handle=(xs.filter (selected shared left)).map (fun q => loc q.point) ∧
      ∀ k,¬temporary k → t.reg k=s.reg k := by
  let u := s.put 37 (.scalar (if s.reg 36=s.reg last then 0 else 1))
  obtain ⟨t,rs,run,done_,ids,keep⟩ := loop_runs last free stop u shared loc left xs path cur
    (by simpa [u,Store.put,Function.update_of_ne (show last≠37 by intro e;exact free (by simp [temporary,e]))] using bound) apart nil_ zero
    (by simp [u,Store.put,Function.update_of_ne (show last≠37 by intro e;exact free (by simp [temporary,e]))])
  have both := Routine.seq_runs 5 ((testAt last).sound 5 (testedAt s last)).1 run
  exact ⟨t,rs,both.mono (by change 2+1+(22*xs.length+1)≤_;omega)
    (by change max s.size (s.size+2*xs.length)≤_;omega),done_,ids,fun k no =>
      (keep k no).trans (Function.update_of_ne (fun eq => no (by simp [temporary,eq])) ..)⟩

theorem scan_runs (s : Mem) (shared : Bool) (loc : Point→ℕ) (left : Point→Prop) (xs : List Cell)
    (path : Path s.heap loc left shared xs) (cur : s.reg 36=head xs) (nil_ : s.reg 5=.nil) (zero : s.reg 19=.scalar 0) :
    ∃ t rs,(scan shared).Runs s t (22*xs.length+4) (s.size+2*xs.length) ∧ Installed s.heap t.heap rs ∧
      rs.map Pair.handle=(xs.filter (selected shared left)).map (fun q => loc q.point) ∧
      ∀ k,¬temporary k → t.reg k=s.reg k := by
  exact scan_to 5 (by unfold temporary; decide) .nil s shared loc left xs path ((firstAt_nil xs).symm ▸ cur) nil_ (by simp) nil_ zero

end DCH.Merger.Physical.PaperReplace.Rooms
