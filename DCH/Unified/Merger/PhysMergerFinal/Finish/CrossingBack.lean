module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.Preceding
import Mathlib.Tactic

/-! The physical crossing loop writes every predecessor as it appends its new archive header. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Finish
open PointerMachine HeapFrame DCH.Unified.JoinDelete DisjointCore DisjointCoreBack
open TieBookWrapper (Heap Row Split)
open GuardWindowBridge.Schedule
open FingerTree24Mut (Step)
open scoped Classical
open _root_.DCH.Unified.Merger.PhysMergerFinal.Finish.Normal (Predecessors)
open DisjointCoreWindow.ArchivePath (Walk Both)
variable {h g : Heap} {p : Word} {l r : List ℕ}

open CrossingWire
namespace Previous
private theorem tape_walk {h g : Heap} {j : Fin 10} {rows : List (ℕ × Row)}
    (tape : Tape h j rows) (read : ∀ {i r}, h.lookup i = some r → g.lookup i = some r) :
    Walk g j (rows.map Prod.fst) := by
  induction rows with
  | nil => trivial
  | cons row rows ih =>
    exact ⟨⟨_,read tape.1,Function.update_self ..⟩,ih tape.2⟩


theorem paths {s : WireStore} {d c f : Heap} {ps : List Item}
    (inv : Inventory s d c f ps) (ok : Check ps) (b : Bool) :
    Both s.heap (sideIds ps b) := by
  refine ⟨tape_walk (inv.siteRows b) inv.split.read,reverse_walk ?_⟩
  exact (predecessors (inv.siteRows b) (ok _)).transfer
    (fun _ _ _ lk => ⟨_,inv.split.read lk,rfl⟩)

theorem walk_run {s : WireStore} {d c f : Heap} {ps : List Item} {es : List Event}
    (inv : Inventory s d c f ps) (ok : Check ps) (queue : QueueRows f es) (rows : DividerRows d f es)
    (nd : (boxIds ps ++ dividers es).Nodup) (cur : s.reg 0 = headE es) :
    ∃ t d' c' added, wireCrossingsRoutine.Runs s t
      ((wireStep.cost+2)*es.length+1) (s.size+5*es.length) ∧
      Inventory t d' c' f (ps++added) ∧ Check (ps++added) := by
  induction es generalizing s d c ps with
  | nil =>
    have end_ := whileNeq_done (body:=wireStep.toRoutine 8) (g:=8) (cur.trans inv.nil.symm)
    exact ⟨s,d,c,[],by simpa [wireCrossingsRoutine] using end_,by simpa using inv,
      by simpa using ok⟩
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
    obtain ⟨t,d',c',added,run,out,test⟩ :=
      ih first.2 (extend ok) rest tail simple ((publish_control s e q ps).1.trans next)
    have neq : s.reg 0 ≠ s.reg 8 := by rw [cur,inv.nil]; simp [headE,Arena.front]
    have sz := first.1.output_size
    refine ⟨t,d',c',p::added,(whileNeq_step (g:=8) neq first.1 run).mono ?_ ?_,
      by simpa [List.append_assoc] using out,by simpa [List.append_assoc] using test⟩
    · simp only [List.length_cons,Nat.mul_succ]; omega
    · simp only [List.length_cons]; omega

theorem loaded {es : List Event} {d f : Heap} (a : Input es d f) :
    let s := wireArgs (headE es) (d ∪ (eventHeap es ∪ f))
    ∃ t ps, wireCrossingsRoutine.Runs s t (88*es.length+1)
      (s.size+5*es.length) ∧ (∀ b, Both t.heap (sideIds ps b)) ∧ (∀ b, t.reg (siteHeadReg b) = front (sideIds ps b)) := by
  intro s
  have queue := a.queue.move (g:=eventHeap es ∪ f) (fun _ _ lk => TieBookWrapper.leftRead lk)
  have rows : DividerRows d (eventHeap es ∪ f) es := by
    intro e m
    obtain ⟨q,good,rd⟩ := a.rows e m
    exact ⟨q,good.move (fun _ _ lk => TieBookWrapper.rightRead a.split lk),rd⟩
  obtain ⟨t,d',c,ps,run,inv,ok⟩ :=
    walk_run (Inventory.init (ev:=headE es) a.dividersSeparate) (fun _ => trivial) queue rows a.unique
      (by simp [wireArgs])

  exact ⟨t,ps,by simpa only [wireStep_cost] using run,paths inv ok,inv.siteHead⟩

end Previous


theorem crossingBack {es : List Event} {d f : Heap} (a : Input es d f)
    {t : WireStore} {d' c : Heap} {ps : List Item}
    {n m} (run : wireCrossingsRoutine.Runs (wireArgs (headE es) (d ∪ (eventHeap es ∪ f))) t n m)
    (res : Output t es d f d' c ps) (b : Bool) :
    Walk t.heap 0 ((sideSites ps b).map SiteData.addr).reverse := by
  obtain ⟨u,aux,go,both,top⟩ := Previous.loaded a
  obtain rfl := deterministic run go
  rw [sideSites_ids]
  have curr := WireToBack.crossingWalk res b
  rw [sideSites_ids] at curr
  rw [same_walk curr (both b).1 ((res.inventory.siteHead b).symm.trans (top b))]
  exact (both b).2

end DCH.Unified.Merger.PhysMergerFinal.Finish
