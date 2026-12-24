module
public import DCH.Unified.Merger.PhysMergerFinal.RenewPrep.Scans

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.RenewPrep
open PointerMachine HeapFrame DCH.Unified.JoinDelete
open TieBookWrapper (Heap Row Mem Micro Code Split)
open SymbolicCreate

theorem Tape.count {j h head ps} (a : Tape j h head ps) : h.keys.card = ps.length := by
  obtain ⟨ids,keys,nd,_,rows⟩ := a.rows
  rw [keys,List.toFinset_card_of_nodup nd,rows.length_eq]

def scan (read : Micro) (j : Fin 10) : Code := .seq 8 (rClear 1) (loop read j)
def scanForward (read : Micro) (j : Fin 10) : Code :=
  .seq 8 (scan read j) (reverseSpine j 1 0 2 8)

theorem scan_runs {read : Micro} {layout : ℕ → Row → Payload → Prop} {j link : Fin 10}
    {s : Mem} {base : Heap} {ps : List Payload} {stop : Word}
    (reader : Reader read base layout link) (sub : HeapSub base s.heap)
    (src : Chain base layout link stop (s.reg 0) ps) (end_ : s.reg 10 = stop) :
    ∃ t g, (scan read j).Runs s t (23*ps.length+3) (s.size+ps.length) ∧
      Split t.heap g s.heap ∧ Tape j g (t.reg 1) ps.reverse := by
  let u := s.put 1 .nil
  have part : Split u.heap ∅ s.heap := ⟨Finmap.empty_union.symm,TieBookWrapper.emptySep _⟩
  have tape : Tape j ∅ (u.reg 1) [] := ⟨[],by simp,.nil,by simp [Spine,u,Store.put],.nil⟩
  have cur : s.reg 0 = u.reg 0 := by simp +decide [u,Store.put]
  have last : u.reg 10 = stop := by simp +decide [u,Store.put,end_]
  obtain ⟨t,g,go,out,a⟩ := loop_runs reader sub src cur.symm last part tape
  have eq : u.size = s.size := rfl
  exact ⟨t,g,(Routine.seq_runs 8 (rClear_runs s 1) go).mono (by omega) (by omega),
    out,by simpa using a⟩

theorem scanForward_runs {read : Micro} {layout : ℕ → Row → Payload → Prop} {j link : Fin 10}
    {s : Mem} {base : Heap} {ps : List Payload} {stop : Word}
    (reader : Reader read base layout link) (sub : HeapSub base s.heap)
    (src : Chain base layout link stop (s.reg 0) ps) (end_ : s.reg 10 = stop) :
    ∃ t g, (scanForward read j).Runs s t (32*ps.length+9) (s.size+ps.length) ∧
      Split t.heap g s.heap ∧ Tape j g (t.reg 0) ps := by
  obtain ⟨u,h,go,part,⟨ids,keys,nd,spine,rows⟩⟩ := scan_runs (j:=j) reader sub src end_
  obtain ⟨t,g,run,heap,sep,k,path,keep,_,_,_⟩ := reverseSpine_runs j 1 0 2 8
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    part.eq part.sep keys nd spine
  have len : ids.length = ps.length := by simpa using rows.length_eq
  have sz := go.output_size
  have new : List.Forall₂ (fun a p => ∃ r : Row, g.lookup a = some r ∧
      ∀ i : Fin 3, (i.castLE (by decide) : Fin 10) ≠ j → r (i.castLE (by decide)) = p i)
      ids.reverse ps.reverse.reverse := (List.rel_reverse rows).imp (fun _ _ ⟨r,lk,e⟩ => by
    obtain ⟨v,rd,q⟩ := keep _ _ lk
    exact ⟨v,rd,fun i n => (q _ n).trans (e i n)⟩)
  rw [List.reverse_reverse] at new
  exact ⟨t,g,(Routine.seq_runs 8 go run).mono (by rw [len];omega) (max_le le_rfl sz),
    ⟨heap,sep⟩,⟨ids.reverse,by simp [k,keys],(by simpa using nd),path,new⟩⟩

end DCH.Unified.Merger.PhysMergerFinal.RenewPrep
