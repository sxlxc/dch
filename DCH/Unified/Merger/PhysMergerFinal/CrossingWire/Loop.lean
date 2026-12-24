module
public import DCH.Unified.Merger.PhysMergerFinal.CrossingWire.Step

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.CrossingWire
open PointerMachine HeapFrame DCH.Unified.JoinDelete DisjointCore DisjointCoreBack
open TieBookWrapper (Heap Row Split)
open GuardWindowBridge.Schedule
open FingerTree24Mut (Step)
open scoped Classical

def QueueRows (f : Heap) : List Event → Prop
  | [] => True
  | e::es => f.lookup e.slot = some e.row ∧ e.row 2 = .ptr e.query.sep ∧
    e.row 3 = headE es ∧ QueueRows f es

def DividerRows (d f : Heap) (es : List Event) :=
  ∀ e ∈ es, ∃ q : Edges, q.Ready f e ∧ d.lookup e.query.sep = some q.divider

def ItemsFor (f : Heap) (d : Heap) (ps : List Item) (es : List Event) :=
  ps.map Item.event = es ∧ ∀ p ∈ ps, p.edges.Ready f p.event ∧
    d.lookup p.event.query.sep = some p.edges.divider

theorem boxIds_eq (ps : List Item) : boxIds ps = dividers (ps.map Item.event) := by
  simp [boxIds,boxTape,Item.box,dividers,List.map_map,Function.comp_def]

theorem publishBoxes_keep {d : Heap} {ps : List Item} {p : Item} {i : ℕ}
    (a : i ≠ p.event.query.sep) (b : i ∉ boxIds ps) :
    (publishBoxes d ps p).lookup i = d.lookup i := by
  exact (updField_lookup_ne _ _ (fun e => b (List.mem_of_getLast? e))).trans
    (updField_lookup_ne _ _ (fun e => a (Option.some.inj e).symm))

theorem loop_runs {s : WireStore} {d c f : Heap} {ps : List Item} {es : List Event}
    (inv : Inventory s d c f ps) (queue : QueueRows f es) (rows : DividerRows d f es)
    (nd : (boxIds ps ++ dividers es).Nodup) (cur : s.reg 0 = headE es) :
    ∃ t d' c' added, wireCrossingsRoutine.Runs s t
      ((wireStep.cost+2)*es.length+1) (s.size+5*es.length) ∧
      Inventory t d' c' f (ps++added) ∧ d'.keys = d.keys ∧
      ItemsFor f d added es ∧ t.reg 0 = .nil := by
  induction es generalizing s d c ps with
  | nil =>
    have end_ := whileNeq_done (body:=wireStep.toRoutine 8) (g:=8) (cur.trans inv.nil.symm)
    exact ⟨s,d,c,[],by simpa [wireCrossingsRoutine] using end_,by simpa using inv,
      rfl,⟨rfl,by simp⟩,cur⟩
  | cons e es ih =>
    obtain ⟨event,sep,next,rest⟩ := queue
    obtain ⟨q,good,rd⟩ := rows _ List.mem_cons_self
    have off : e.query.sep ∉ boxIds ps := by
      exact fun m => (List.nodup_append.mp nd).2.2 _ m _ List.mem_cons_self rfl
    let p := newItem s e q ps
    let u := publishItem s e q ps
    let b := publishBoxes d ps p
    let a := publishSites c ps p
    have first := inv.step good cur event sep rd off
    have keep (v : Event) (m : v ∈ es) : b.lookup v.query.sep = d.lookup v.query.sep := by
      have vmem : v.query.sep ∈ dividers es := List.mem_map_of_mem m
      exact publishBoxes_keep
        (fun eq => (List.nodup_cons.mp (List.nodup_append.mp nd).2.1).1 (by change e.query.sep ∈ dividers es; rw [← show v.query.sep = e.query.sep from eq]; exact vmem))
        (fun k => (List.nodup_append.mp nd).2.2 _ k _ (.tail _ vmem) rfl)
    have tail : DividerRows b f es := by
      intro v m
      obtain ⟨q,good,rd⟩ := rows v (.tail _ m)
      exact ⟨q,good,(keep v m).trans rd⟩
    have simple : (boxIds (ps++[p]) ++ dividers es).Nodup := by
      rw [boxIds_append,List.append_assoc]
      exact nd
    obtain ⟨t,d',c',added,run,out,key,⟨order,orig⟩,stop⟩ :=
      ih first.2 rest tail simple ((publish_control s e q ps).1.trans next)
    have neq : s.reg 0 ≠ s.reg 8 := by rw [cur,inv.nil]; simp [headE,Arena.front]
    have sz := first.1.output_size
    refine ⟨t,d',c',p::added,(whileNeq_step (g:=8) neq first.1 run).mono ?_ ?_,
      by simpa [List.append_assoc] using out,key.trans (boxes_keys ..),⟨by simp [p,newItem,order],?_⟩,stop⟩
    · simp only [List.length_cons,Nat.mul_succ]; omega
    · simp only [List.length_cons]; omega
    intro v m
    rcases List.mem_cons.mp m with rfl|m
    · exact ⟨good,rd⟩
    have ve : v.event ∈ es := order ▸ List.mem_map_of_mem m
    exact ⟨(orig _ m).1,(keep _ ve).symm.trans (orig _ m).2⟩

end DCH.Unified.Merger.PhysMergerFinal.CrossingWire
