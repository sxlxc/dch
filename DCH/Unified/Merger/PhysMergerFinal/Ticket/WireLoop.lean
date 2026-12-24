module
public import DCH.Unified.Merger.PhysMergerFinal.CrossingWire
import Mathlib.Tactic

/-! The wiring routine retains any predicate on the chosen edge witnesses. In particular, those witnesses can be the actual lane entries, not just cache-equivalent locators. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Start.Ticket
open scoped Classical
set_option maxHeartbeats 800000


open PointerMachine HeapFrame DCH.Unified.JoinDelete DisjointCore DisjointCoreBack
open TieBookWrapper (Heap Row Split)
open GuardWindowBridge.Schedule CrossingWire

variable {s : WireStore} {d c f : Heap} {ps : List Item} {es : List Event}
  {P : Event → Edges → Prop}

def Supply (P : Event → Edges → Prop) (d f : Heap) (es : List Event) :=
  ∀ e ∈ es, ∃ q : Edges, q.Ready f e ∧ d.lookup e.query.sep = some q.divider ∧ P e q

theorem wire_loop (inv : Inventory s d c f ps) (queue : QueueRows f es)
    (rows : Supply P d f es)
    (nd : (boxIds ps ++ dividers es).Nodup) (cur : s.reg 0 = headE es) :
    ∃ t d' c' added, wireCrossingsRoutine.Runs s t
      ((wireStep.cost+2)*es.length+1) (s.size+5*es.length) ∧
      Inventory t d' c' f (ps++added) ∧ d'.keys = d.keys ∧
      ItemsFor f d added es ∧ t.reg 0 = .nil ∧ ∀ p ∈ added, P p.event p.edges := by
  induction es generalizing s d c ps with
  | nil =>
    have stop := whileNeq_done (body:=wireStep.toRoutine 8) (g:=8) (cur.trans inv.nil.symm)
    exact ⟨s,d,c,[],by simpa [wireCrossingsRoutine] using stop,by simpa using inv,
      rfl,⟨rfl,by simp⟩,cur,by simp⟩
  | cons e es ih =>
    obtain ⟨event,sep,next,rest⟩ := queue
    obtain ⟨q,good,rd,cert⟩ := rows _ List.mem_cons_self
    obtain ⟨_,tail,off⟩ := List.nodup_append.mp nd
    let p := newItem s e q ps
    let boxes := publishBoxes d ps p
    have first := inv.step good cur event sep rd (fun m => off _ m _ List.mem_cons_self rfl)
    have keep (a : Event) (m : a ∈ es) : boxes.lookup a.query.sep = d.lookup a.query.sep := by
      have me : a.query.sep ∈ dividers es := List.mem_map_of_mem m
      exact publishBoxes_keep (fun h => (List.nodup_cons.mp tail).1 (List.mem_map.mpr ⟨a,m,h⟩))
        (fun h => off _ h _ (.tail _ me) rfl)
    have supply : Supply P boxes f es := by
      intro a m
      obtain ⟨z,h,lk,valid⟩ := rows a (.tail _ m)
      exact ⟨z,h,(keep a m).trans lk,valid⟩
    have simple : (boxIds (ps++[p]) ++ dividers es).Nodup := by
      rw [boxIds_append,List.append_assoc]
      exact nd
    obtain ⟨t,d',c',added,run,out,key,⟨order,orig⟩,stop,known⟩ :=
      ih first.2 rest supply simple ((publish_control s e q ps).1.trans next)
    have neq : s.reg 0 ≠ s.reg 8 := by rw [cur,inv.nil]; simp [headE,Arena.front]
    have sz := first.1.output_size
    refine ⟨t,d',c',p::added,(whileNeq_step (g:=8) neq first.1 run).mono ?_ ?_,
      by simpa [List.append_assoc] using out,key.trans (boxes_keys ..),
      ⟨by simp [p,newItem,order],?_⟩,stop,List.forall_mem_cons.mpr ⟨cert,known⟩⟩
    · simp only [List.length_cons,Nat.mul_succ]; omega
    · simp only [List.length_cons]; omega
    intro a m
    rcases List.mem_cons.mp m with rfl|m
    · exact ⟨good,rd⟩
    have mem : a.event ∈ es := order ▸ List.mem_map_of_mem m
    exact ⟨(orig _ m).1,(keep _ mem).symm.trans (orig _ m).2⟩

theorem wire_claims (a : CrossingWire.Input es d f) (supply : Supply P d f es) :
    let s := wireArgs (headE es) (d ∪ (eventHeap es ∪ f))
    ∃ t d' c ps, wireCrossingsRoutine.Runs s t (88*es.length+1)
      (s.size+5*es.length) ∧ CrossingWire.Output t es d f d' c ps ∧
        ∀ p ∈ ps, P p.event p.edges := by
  intro s
  have queue := a.queue.move (g:=eventHeap es ∪ f) (fun _ _ lk => TieBookWrapper.leftRead lk)
  have rows : Supply P d (eventHeap es ∪ f) es := by
    intro e m
    obtain ⟨q,good,rd,cert⟩ := supply e m
    exact ⟨q,good.move (fun _ _ lk => TieBookWrapper.rightRead a.split lk),rd,cert⟩
  obtain ⟨t,d',c,ps,run,inv,key,orig,stop,valid⟩ :=
    wire_loop (Inventory.init (ev:=headE es) a.dividersSeparate) queue rows a.unique
      (by simp [wireArgs])
  simp only [List.nil_append] at inv
  have len : ps.length = es.length := by simpa using congrArg List.length orig.1
  refine ⟨t,d',c,ps,by simpa only [wireStep_cost] using run,⟨inv,orig,key,?_,stop,⟨rfl,a.split⟩,
    key.trans a.keys,inv.dividerPreservation orig a.keys,a.unique⟩,valid⟩
  rw [inv.allocated,List.toFinset_card_of_nodup inv.unique,addrs_count,len]

end DCH.Unified.Merger.PhysMergerFinal.Start.Ticket
