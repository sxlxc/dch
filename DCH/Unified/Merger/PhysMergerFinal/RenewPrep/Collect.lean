module
public import DCH.Unified.Merger.DisjointCoreBack.Slab
public import DCH.Unified.Merger.MergerBands.Project

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.RenewPrep
open PointerMachine HeapFrame DCH.Unified.JoinDelete
open TieBookWrapper (Heap Row Mem Micro Code Split)
open FingerTree24Mut (Step)
open SymbolicCreate

abbrev Payload := Fin 3 → Word

def loaded (s : Mem) (next : Word) (p : Payload) : Mem :=
  (((s.put 2 (p 0)).put 3 (p 1)).put 4 (p 2)).put 0 next

def push (j : Fin 10) : Micro := .seqList
  [.alloc 7,.write 7 0 2,.write 7 1 3,.write 7 2 4,.write 7 j 1,.copy 7 1]

def cell (j : Fin 10) (p : Payload) (tail : Word) : Row :=
  Function.update (Function.update (Function.update
    (Function.update (fun _ => .nil) 0 (p 0)) 1 (p 1)) 2 (p 2)) j tail

def loop (read : Micro) (j : Fin 10) : Code :=
  repeatWhileNeq 0 10 8 (.seq 8 (read.toRoutine 8) ((push j).toRoutine 8))

structure Tape (j : Fin 10) (h : Heap) (head : Word) (ps : List Payload) : Prop where
  rows : ∃ ids, h.keys = ids.toFinset ∧ ids.Nodup ∧ Spine j h head ids ∧
    List.Forall₂ (fun a p => ∃ r, h.lookup a = some r ∧
      ∀ i : Fin 3, (i.castLE (by decide) : Fin 10) ≠ j → r (i.castLE (by decide)) = p i) ids ps

theorem push_runs (j : Fin 10) {s : Mem} {h f : Heap} {ps : List Payload} (p : Payload)
    (part : Split s.heap h f) (old : Tape j h (s.reg 1) ps)
    (fields : s.reg 2 = p 0 ∧ s.reg 3 = p 1 ∧ s.reg 4 = p 2) :
    ∃ t g, ((push j).toRoutine 8).Runs s t 11 (s.size+1) ∧ Split t.heap g f ∧
      Tape j g (t.reg 1) (p::ps) ∧ t.reg 0 = s.reg 0 ∧ t.reg 10 = s.reg 10 := by
  obtain ⟨ids,keys,nd,path,rows⟩ := old.rows
  let a := s.heap.keys.sup Nat.succ
  let r := cell j p (s.reg 1)
  let t : Mem := ⟨((s.put 7 (.ptr a)).put 1 (.ptr a)).reg,s.heap.insert a r⟩
  have ev : (push j).exec s = some t := by
    simp +decide [push,Step.seqList,Step.exec,t,a,r,cell,Store.put,fields.1,fields.2.1,fields.2.2]
  have new : a ∉ h ∧ a ∉ f := part.fresh (fresh_notMem_heap s.heap)
  have fr : a ∉ ids := fun m => new.1 (Finmap.mem_keys.mp (keys.symm ▸ List.mem_toFinset.mpr m))
  have move {i : ℕ} {v : Row} (lk : h.lookup i = some v) : (h.insert a r).lookup i = some v :=
    (Finmap.lookup_insert_of_ne _ (fun (e : i = a) => new.1 (e ▸ Finmap.mem_of_lookup_eq_some lk))).trans lk
  refine ⟨t,h.insert a r,(Step.sound _ _ ev).1,part.insert new.2 r,⟨a::ids,?_,
    List.nodup_cons.mpr ⟨fr,nd⟩,⟨by simp [t,Store.put],r,Finmap.lookup_insert _,?_⟩,
    .cons ⟨r,Finmap.lookup_insert _,?_⟩ (rows.imp (fun _ _ ⟨v,lk,e⟩ => ⟨v,move lk,e⟩))⟩,
    by simp +decide [t,Store.put],by simp +decide [t,Store.put]⟩
  · simp [keys_insert_eq,keys]
  · rw [show r j = s.reg 1 by simp [r,cell]]
    exact path.mono fun i m => Finmap.lookup_insert_of_ne _ (fun e => fr (e ▸ m))
  intro i off
  fin_cases i <;> simp_all +decide [r,cell]

def Reader (read : Micro) (f : Heap) (layout : ℕ → Row → Payload → Prop) (link : Fin 10) :=
  ∀ (s : Mem) i r p, HeapSub f s.heap → s.reg 0 = .ptr i →
    f.lookup i = some r → layout i r p →
    (read.toRoutine 8).Runs s (loaded s (r link) p) 9 s.size

-- The source link is specified independently of the output list's link.
inductive Chain (h : Heap) (layout : ℕ → Row → Payload → Prop) (link : Fin 10) (stop : Word) :
    Word → List Payload → Prop
  | done : Chain h layout link stop stop []
  | more {i r p ps} (off : Word.ptr i ≠ stop) (lk : h.lookup i = some r)
      (payload : layout i r p) (rest : Chain h layout link stop (r link) ps) :
      Chain h layout link stop (.ptr i) (p::ps)

theorem loop_runs {read : Micro} {layout : ℕ → Row → Payload → Prop} {j link : Fin 10}
    {s : Mem} {h f base : Heap} {ps acc : List Payload} {w stop : Word}
    (reader : Reader read base layout link) (sub : HeapSub base f)
    (src : Chain base layout link stop w ps) (cur : s.reg 0 = w) (end_ : s.reg 10 = stop)
    (part : Split s.heap h f) (old : Tape j h (s.reg 1) acc) :
    ∃ t g, (loop read j).Runs s t (23*ps.length+1) (s.size+ps.length) ∧
      Split t.heap g f ∧ Tape j g (t.reg 1) (ps.reverse ++ acc) := by
  induction src generalizing s h acc with
  | done => exact ⟨s,h,whileNeq_done (cur.trans end_.symm),part,old⟩
  | @more i r p ps off lk payload _ ih =>
    let u := loaded s (r link) p
    have first_ := reader s i r p (fun a b l => part.eq ▸ TieBookWrapper.rightRead part.sep (sub a b l)) cur lk payload
    obtain ⟨v,g,wr,split,tape,next,halt⟩ := push_runs j (s:=u) p part old
      (by simp +decide [u,loaded,Store.put])
    have tail : v.reg 0 = r link := next.trans (by simp [u,loaded,Store.put])
    have fence : v.reg 10 = stop := halt.trans (by simp +decide [u,loaded,Store.put,end_])
    obtain ⟨t,k,go,out,rows⟩ := ih tail fence split tape
    have eq : u.size = s.size := rfl
    have sz := wr.output_size
    have ne : s.reg 0 ≠ s.reg 10 := by rwa [cur,end_]
    exact ⟨t,k,(whileNeq_step ne (Routine.seq_runs 8 first_ wr) go).mono
      (by simp;omega) (by simp;omega),out,by simpa using rows⟩

end DCH.Unified.Merger.PhysMergerFinal.RenewPrep
