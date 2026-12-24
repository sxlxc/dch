module

public import DCH.Merger.Machine.BridgeRayFromDirectory

/-! Create the four endpoint cursors by bounded scans from both source
headers. The routine allocates a single private row and retains every
original row verbatim. -/

@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.BridgeCode.RayScan
open PointerMachine FingerTree.Code SourceSplice Overlay
open Publish (Allocated)
open scoped Classical

def seedEnds (g left : Bool) : Code := .seq (load (header g) (endField left) 22) (load (header (!g)) (endField left) 36)
def seedRay (g left : Bool) : Routine R F := .seq 5 ((seedEnds g left).code 5)
  (.seq 5 (.branch (.equal 36 5) (emptyFinger.code 5) (finger left)) ((finishMove g left).code 5))
def seedCost (g left : Bool) (n : ℕ) := (seedEnds g left).cost+emptyFinger.cost+bootCost left+(finishMove g left).cost+4+unit left*n

theorem seed_one (g left : Bool) (s : Mem) (xs : Bool→List Cell) (roots : Bool→ℕ) (dir : ℕ)
    (sources : ∀ i,Thread s.heap (roots i) (xs i)) (hdr : ∀ i,s.reg (header i)=.ptr (roots i))
    (park : s.reg 38=.ptr dir) (live : dir∈s.heap.keys) (nil_ : s.reg 5=.nil) (zero : s.reg 19=.scalar 0) :
    ∃ u,(seedRay g left).Runs s u (seedCost g left (xs g).length) s.size ∧
      u.heap=setField s.heap dir (fingerField g left) (slotWord xs g left) ∧ ∀ k,repairSafe k → u.reg k=s.reg k := by
  let o := tipOf (xs (!g)) left
  let X := oriented left (xs g)
  let cur := atRay xs g left
  let v := (s.put 22 (word X.head?)).put 36 (word o)
  have a : (load (header g) (endField left) 22 : Code).exec s=some (s.put 22 (word X.head?)) :=
    read_exec (hdr _) (by rw [show X.head?=tipOf (xs g) left from oriented_tip ..];exact endpoint_read (sources _) left)
  have b : (load (header (!g)) (endField left) 36 : Code).exec (s.put 22 (word X.head?))=some v :=
    read_exec ((Function.update_of_ne (by cases g <;> decide : header (!g)≠22) ..).trans (hdr _)) (endpoint_read (sources _) left)
  have init : (seedEnds g left).exec s=some v := by simp only [seedEnds,Script.exec,a,Option.bind_some,b]
  have frameV (k : Reg) (safe : repairSafe k) : v.reg k=s.reg k := by
    have n : k≠22 := fun e => safe.1 (by simp [e]);simp [v,Store.put,safe.2,n]
  have mid : ∃ u k,(Routine.branch (.equal 36 5) (emptyFinger.code 5) (finger left)).Runs v u k s.size ∧ u.heap=s.heap ∧
      positioned u cur ∧ k≤emptyFinger.cost+bootCost left+unit left*(xs g).length+1 ∧ ∀ i,repairSafe i → u.reg i=s.reg i := by
    cases src : o with
    | none =>
      let u := (v.put 22 .nil).put 23 .nil
      have act : emptyFinger.exec v=some u := rfl
      have stop : (Comparison.equal 36 5).target v=some true := by simp [Comparison.target,v,Store.put,src,word,nil_]
      have run := Routine.branch_runs (P:=emptyFinger.code 5) (Q:=finger left) stop (Script.sound _ 5 act).1
      refine ⟨u,_,run.mono le_rfl (by simp [v,Store.size,Store.put]),rfl,?_,by omega,?_⟩
      · change positioned u (atTip X left o);rw [src];exact ⟨rfl,rfl⟩
      · intro i h
        have n : i≠22 := fun e => h.1 (by simp [e]);have m : i≠23 := fun e => h.1 (by simp [e])
        exact (Function.update_of_ne m ..).trans ((Function.update_of_ne n ..).trans (frameV i h))
    | some c =>
      have yes : (Comparison.equal 36 5).target v=some false := by simp [Comparison.target,v,Store.put,src,word,nil_]
      have p : v.reg 36=.ptr c.addr := by simp [v,Store.put,src,word]
      have m : c∈xs (!g) := by cases left;exact List.mem_of_mem_getLast? src;exact List.mem_of_mem_head? src
      obtain ⟨row,data⟩ := oriented_rows (sources g) left
      obtain ⟨u,walk,heap,where_,regs⟩ := finger_run left c X v row data rfl p (Chain.hasPayload (sources _).cells m) nil_ zero
      have go := Routine.branch_runs (P:=emptyFinger.code 5) (Q:=finger left) yes walk
      have len : X.length=(xs g).length := by cases left <;> simp [X,oriented]
      have count := Nat.mul_le_mul_left (unit left) (((crossed_tail left (axis left c.point) X).trans (List.tail_sublist X)).length_le.trans_eq len)
      refine ⟨u,_,go.mono le_rfl (by simp [v,Store.size,Store.put]),heap,?_,by omega,fun i h => (regs i h.1).trans (frameV i h)⟩
      change positioned u (atTip X left o);rw [src];exact where_
  obtain ⟨u,k,run,heap,where_,count,regs⟩ := mid
  have write : (finishMove g left).exec u=some {u with heap:=setField u.heap dir (fingerField g left) (u.reg 22)} :=
    putField_exec ((regs 38 (by unfold repairSafe fingerSafe;decide)).trans park) (heap ▸ live)
  have act := Routine.seq_runs 5 (Script.sound _ 5 init).1 (Routine.seq_runs 5 run (Script.sound _ 5 write).1)
  refine ⟨_,act.mono (by dsimp only [seedCost];omega) (by have sz : u.size=s.size := congrArg (fun h => h.keys.card) heap;simp [sz]),?_,regs⟩
  change setField u.heap dir (fingerField g left) (u.reg 22)=_;rw [heap,where_.1];rfl

private theorem preserved {s t : Mem} {dir g left w} (live : dir∈s.heap.keys)
    (heap : t.heap=setField s.heap dir (fingerField g left) w) {r ys} (old : Thread s.heap r ys) : Thread t.heap r ys := by
  apply VisibleFlags.Thread.copy old;intro a f ok
  have ne : f≠fingerField g left := by rcases ok with rfl|rfl|rfl <;> cases g <;> cases left <;> decide
  rw [heap,set_read live];simp [ne]

theorem seed_pass (is : List Ray) (s : Mem) (xs : Bool→List Cell) (roots : Bool→ℕ) (dir : ℕ)
    (sources : ∀ i,Thread s.heap (roots i) (xs i)) (hdr : ∀ i,s.reg (header i)=.ptr (roots i))
    (park : s.reg 38=.ptr dir) (live : dir∈s.heap.keys) (nil_ : s.reg 5=.nil) (zero : s.reg 19=.scalar 0) :
    ∃ t,(pass seedRay is).Runs s t (costList (fun i => seedCost i.1 i.2 (xs i.1).length) is) s.size ∧
      t.heap=repaint dir xs is s.heap ∧ ∀ i,repairSafe i → t.reg i=s.reg i := by
  induction is generalizing s with
  | nil => exact ⟨s,(Routine.skip_runs s).mono (Nat.zero_le _) le_rfl,rfl,fun _ _ => rfl⟩
  | cons i is ih =>
    obtain ⟨u,one,heap,regs⟩ := seed_one i.1 i.2 s xs roots dir sources hdr park live nil_ zero
    have eq : u.heap.keys=s.heap.keys := heap ▸ set_keys ..
    obtain ⟨t,tail_,more,held⟩ := ih u (fun j => preserved live heap (sources j)) (fun j => (regs _ (by unfold repairSafe fingerSafe;cases j <;> decide)).trans (hdr j))
      ((regs 38 (by unfold repairSafe fingerSafe;decide)).trans park) (eq ▸ live) ((regs 5 (by unfold repairSafe fingerSafe;decide)).trans nil_)
      ((regs 19 (by unfold repairSafe fingerSafe;decide)).trans zero)
    have size : u.size=s.size := congrArg Finset.card eq
    exact ⟨t,(Routine.seq_runs 5 one tail_).mono le_rfl (by simp [size]),by rw [more,repaint,heap];rfl,fun j h => (held j h).trans (regs j h)⟩

def createDirectory : Routine R F := .seq 5 (allocate 38) (pass seedRay allRays)

private theorem spare {dir : ℕ} (xs : Bool→List Cell) (is : List Ray) (h : Storage) (live : dir∈h.keys)
    (f : Fin 9) (unused : ∀i,f≠rayField i) : read (repaint dir xs is h) dir f=read h dir f := by
  induction is generalizing h with
  | nil => rfl
  | cons i is ih =>
    rw [repaint,ih _ (by rwa [set_keys]),set_read live]
    simp [unused i]

theorem create_directory_fields (s : Mem) (xs : Bool→List Cell) (roots : Bool→ℕ)
    (sources : ∀ i,Thread s.heap (roots i) (xs i)) (hdr : ∀ i,s.reg (header i)=.ptr (roots i))
    (nil_ : s.reg 5=.nil) (zero : s.reg 19=.scalar 0) :
    ∃ t dir,createDirectory.Runs s t (2+costList (fun i => seedCost i.1 i.2 (xs i.1).length) allRays) (s.size+1) ∧
      Directory t.heap dir xs ∧ t.reg 38=.ptr dir ∧ Allocated s.heap t.heap [dir] ∧
      (∀f,(∀i,f≠rayField i) → read t.heap dir f=some .nil) ∧ ∀ k,repairSafe k → k≠38 → t.reg k=s.reg k := by
  let dir := fresh s
  let u := allocation s 38
  have alloc : Allocated s.heap u.heap [dir] := Allocated.push .nil _ _ (fresh_unused s)
  have sources' (i) : Thread u.heap (roots i) (xs i) := by
    let src := sources i
    have f := links_lift alloc src.forward
    refine ⟨f,links_lift alloc src.backward,src.unique,build_chain _ f.2 ?_⟩
    intro q m;exact payload_lift alloc (Chain.hasPayload src.cells m)
  have live : dir∈u.heap.keys := by simp [u,dir,allocation,insertKeys]
  obtain ⟨t,run,heap,frame_⟩ := seed_pass allRays u xs roots dir sources'
    (fun i => (Function.update_of_ne (by cases i <;> decide : header i≠38) ..).trans (hdr i)) rfl live nil_ zero
  have size : u.size=s.size+1 := by simp [u,allocation,Store.size,insertKeys,Finset.card_insert_of_notMem (fresh_unused s)]
  have liveT : dir∈t.heap.keys := heap ▸ repaint_keys dir xs allRays u.heap ▸ live
  obtain ⟨row,at_⟩ := Option.isSome_iff_exists.mp (Finmap.lookup_isSome.mpr (Finmap.mem_keys.mp liveT))
  have final : t.heap=s.heap.insert dir row := by
    apply Finmap.ext_lookup;intro a
    by_cases same : a=dir
    · subst a;rw [Finmap.lookup_insert];exact at_
    · rw [heap,repaint_frame dir xs allRays u.heap a same]
      simp [u,allocation,dir,Finmap.lookup_insert_of_ne,same]
  refine ⟨t,dir,(Routine.seq_runs 5 (allocate_runs s 38) run).mono (by omega) (by simp [size]),?_,
    (frame_ 38 (by unfold repairSafe fingerSafe;decide)).trans rfl,final ▸ Allocated.push .nil _ _ (fresh_unused s),?_,
    fun k h n => (frame_ k h).trans (Function.update_of_ne n ..)⟩
  · intro i
    have mem : i∈allRays := by obtain ⟨g,left⟩ := i;cases g <;> cases left <;> decide
    rw [heap,repaint_slot _ _ _ _ live,ite_eq_left mem]
  · intro f unused
    rw [heap,spare xs _ u.heap live f unused]
    simp [u,allocation,dir,FingerTree.Code.read]

theorem create_directory (s : Mem) (xs : Bool→List Cell) (roots : Bool→ℕ)
    (sources : ∀ i,Thread s.heap (roots i) (xs i)) (hdr : ∀ i,s.reg (header i)=.ptr (roots i))
    (nil_ : s.reg 5=.nil) (zero : s.reg 19=.scalar 0) :
    ∃ t dir,createDirectory.Runs s t (2+costList (fun i => seedCost i.1 i.2 (xs i.1).length) allRays) (s.size+1) ∧
      Directory t.heap dir xs ∧ t.reg 38=.ptr dir ∧ Allocated s.heap t.heap [dir] ∧
      ∀ k,repairSafe k → k≠38 → t.reg k=s.reg k := by
  obtain ⟨t,dir,run,tab,port,allocated,_,hold⟩ := create_directory_fields s xs roots sources hdr nil_ zero
  exact ⟨t,dir,run,tab,port,allocated,hold⟩


end DCH.Merger.Physical.BridgeCode.RayScan
