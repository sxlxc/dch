module
public import DCH.Unified.Merger.PhysMergerFinal.RenewPrep.Boundary

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.RenewPrep
open PointerMachine HeapFrame DCH.Unified.JoinDelete
open TieBookWrapper (Heap Row Mem Code Split)
open FingerTree24Mut (Step)
open DisjointCore DisjointCoreBack DisjointCoreCreate SymbolicCreate

theorem cutLive {b : Heap} {cs : List Cut} (inv : Inventory b (cs.flatMap Cut.ids))
    {o : Option ℕ} (m : ∀ i, o = some i → i ∈ cs.map Cut.addr) : Live b o := by
  intro i e
  rw [inv.keys]
  exact List.mem_toFinset.mpr ((Cut.addr_sub _).subset (m i e))

theorem isolateCuts_runs {s : Mem} {b f : Heap} {e : Slab.Hook} {cs : List Cut}
    (j : Fin 10) (part : Split s.heap b f) (inv : Inventory b (cs.flatMap Cut.ids))
    (slice : CutSlice b e.post e.pre cs) (entry : cutEntry j f e cs)
    (root : s.reg 9 = .ptr e.root) (pre : s.reg 3 = optPtr e.pre)
    (stop : s.reg 10 = optPtr e.post) (nil : s.reg 8 = .nil) :
    ∃ t, (isolateCuts j).Runs s t (5*cs.length+15) s.size ∧
      Split t.heap (detached b cs) f ∧ t.reg 2 = cutFront cs ∧
      t.reg 3 = optPtr e.pre ∧ t.reg 0 = optPtr e.post ∧ t.reg 9 = .ptr e.root := by
  have inc : HeapSub f s.heap := fun _ _ lk => part.eq ▸ TieBookWrapper.rightRead part.sep lk
  have one := enterCut_runs j entry inc root pre nil
  let u := s.put 0 (cutStart cs e.post)
  let v := (u.put 2 (cutFront cs)).put 1 .nil
  have ev : oldHead.exec u = some (u.put 2 (cutFront cs)) := by
    cases cs with
    | nil => simp +decide [oldHead,Step.exec,u,Store.put,cutStart,cutFront,front,optPtr,stop]
    | cons c cs =>
      have off := slice.2.1
      change optPtr (some c.addr) ≠ optPtr e.post at off
      simp +decide [oldHead,Step.exec,u,Store.put,cutStart,cutFront,front,stop,off]
  -- The initial accumulator doubles as the nullable last row to sever.
  have go : (oldHead.toRoutine 8).Runs u (u.put 2 (cutFront cs)) 2 u.size :=
    (Step.sound _ _ ev).1
  have clear := rClear_runs (u.put 2 (cutFront cs)) 1
  obtain ⟨w,walk,heap,last,post,keep⟩ := retireWalk_runs (s:=v) (lastSeen:=none)
    (fun _ _ => part.read) slice (by simp +decide [v,u,Store.put])
    (by simp +decide [v,u,Store.put,stop]) (by simp [v,Store.put,optPtr])
  have hp : w.heap = s.heap := heap
  have part' : Split w.heap b f := hp.symm ▸ part
  have nil' : w.reg 8 = .nil := (keep 8 (by decide) (by decide)).trans
    (by simp +decide [v,u,Store.put,nil])
  have head' : w.reg 2 = cutFront cs := (keep 2 (by decide) (by decide)).trans
    (by simp +decide [v,u,Store.put])
  have last' : w.reg 1 = optPtr (cs.map Cut.addr).getLast? := by simpa [cutLast] using last
  have first : w.reg 2 = optPtr (cs.map Cut.addr).head? := head'
  have tailLive := cutLive inv (fun _ => List.mem_of_getLast?)
  have frontLive := cutLive inv (fun _ => List.mem_of_mem_head?)
  have inHeap {o} (live : Live b o) : Live w.heap o := by
    intro i m
    rw [part'.eq,Finmap.keys_union]
    exact Finset.mem_union_left _ (live i m)
  have wr := poke_runs (s:=w) (src:=1) (dst:=8) 2 last' nil' nil' (inHeap tailLive)
  let x : Mem := ⟨w.reg,updField w.heap (cs.map Cut.addr).getLast? 2 .nil⟩
  have wr' := poke_runs (s:=x) (src:=2) (dst:=8) 7 first nil' nil'
    (by change Live (updField w.heap _ 2 .nil) _; simpa [Live] using inHeap frontLive)
  have toMem {o} (live : Live b o) : ∀ i, o = some i → i ∈ b :=
    fun i m => Finmap.mem_keys.mp (live i m)
  have part'' := part'.poke (toMem tailLive) 2 .nil
  have final := part''.poke (fun i m => Finmap.mem_keys.mp
    (by rw [updField_keys]; exact frontLive i m)) 7 .nil
  have eq : w.size = s.size := congrArg (fun h : Heap => h.keys.card) hp
  have xsz : x.size = s.size := (congrArg Finset.card (updField_keys ..)).trans eq
  refine ⟨_,(Routine.seq_runs 8 one (Routine.seq_runs 8 go (Routine.seq_runs 8 clear
    (Routine.seq_runs 8 walk (Routine.seq_runs 8 wr wr'))))).mono (by omega) ?_,
    final,head',?_,post,?_⟩
  · change max s.size (max s.size (max s.size (max s.size (max w.size x.size)))) ≤ s.size
    simp [eq,xsz]
  · exact (keep 3 (by decide) (by decide)).trans (by simp +decide [v,u,Store.put,pre])
  exact (keep 9 (by decide) (by decide)).trans (by simp +decide [v,u,Store.put,root])

theorem collectCuts_runs {s : Mem} {b f : Heap} {e : Slab.Hook} {cs : List Cut}
    (j : Fin 10) (part : Split s.heap b f) (inv : Inventory b (cs.flatMap Cut.ids))
    (slice : CutSlice b e.post e.pre cs) (entry : cutEntry j f e cs)
    (boundary : Boundary s f e cs) (root : s.reg 9 = .ptr e.root)
    (stop : s.reg 10 = optPtr e.post) (nil : s.reg 8 = .nil) :
    ∃ t, (collectCuts j).Runs s t (5*cs.length+18) s.size ∧
      Split t.heap (detached b cs) f ∧ t.reg 2 = cutFront cs ∧
      t.reg 3 = optPtr e.pre ∧ t.reg 0 = optPtr e.post ∧ t.reg 9 = .ptr e.root := by
  have seek := findPre_runs boundary part slice rfl nil
  obtain ⟨t,run,out,old,pre,post,top⟩ := isolateCuts_runs (s:=s.put 3 (optPtr e.pre))
    j part inv slice entry (by simp +decide [Store.put,root]) (by simp [Store.put])
    (by simp +decide [Store.put,stop]) (by simp +decide [Store.put,nil])
  exact ⟨t,(Routine.seq_runs 8 seek run).mono (by omega) (max_le le_rfl le_rfl),
    out,old,pre,post,top⟩

end DCH.Unified.Merger.PhysMergerFinal.RenewPrep
