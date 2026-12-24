module

public import DCH.Unified.Merger.GuardWindowBridge.Routing
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.GuardWindowBridge
open PointerMachine HeapFrame DCH.Merger DCH.Merger.Physical DCH.Unified.JoinDelete
open DCH.JoinDelete.Physical (Directory)
open MergerReplace CertRefine PerturbCmp Filter PhysMergerImpl MergerBands GuardWindow
open FingerTree24Mut (Step)
open scoped Classical

namespace Arc
open PhysMergerWindow
open Arena (back front)
variable {d : Directory} {J : Inputs} {loc : LocatorTable} {s : Mem}
    {pre post arc acc : List Point}

theorem distinct (a : Routes d J loc s.heap) :
    (J.visible.map loc.locate).Nodup :=
  (Tie.Book.nodup J).map_on (fun _ m _ n e => LocatorTable.injOn a.valid m n e)

theorem walk (a : Routes d J loc s.heap)
    (eq : J.visible = pre ++ arc ++ acc ++ post)
    (cur : s.reg 0 = back ((pre ++ arc).map loc.locate) .nil)
    (stop : s.reg 10 = back (pre.map loc.locate) .nil)
    (nil : s.reg 8 = .nil) (dst : s.reg 6 = head (acc.map (cell d loc)))
    (src : Copy.Source s.heap (.report 9) (acc.map (cell d loc))) :
    ∃ t, loop.Runs s t (14*arc.length+1) s.size ∧
      t.reg 6 = head ((arc++acc).map (cell d loc)) ∧ t.reg 10 = s.reg 10 ∧
      t.reg 12 = s.reg 12 ∧ Hull.Edit s.heap t.heap (arc.map loc.locate) ∧
      Copy.Source t.heap (.report 9) ((arc++acc).map (cell d loc)) := by
  induction arc using List.reverseRecOn generalizing acc s with
  | nil =>
    simp only [List.append_nil] at cur
    exact ⟨s,whileNeq_done (cur.trans stop.symm),dst,rfl,rfl,Hull.Edit.refl ..,src⟩
  | append_singleton arc p ih =>
    have cut : J.visible = (pre++arc)++p::(acc++post) := by simpa [List.append_assoc] using eq
    have ptr : s.reg 0 = .ptr (loc.locate p) := by simp [cur,back]
    have nd := distinct a
    rw [cut,List.map_append,List.map_cons] at nd
    have away := (List.nodup_append.mp nd).2.2
    have ne : s.reg 0 ≠ s.reg 10 := by
      rw [ptr,stop]
      intro e
      apply away _ _ _ List.mem_cons_self rfl
      rw [List.map_append]
      exact List.mem_append_left _ (Arena.back_mem e)
    obtain ⟨u,go,next,top,n,k,m,edit,r,lk,b,l⟩ := step a cut ptr nil
    have tail : Copy.Source u.heap (.report 9) (acc.map (cell d loc)) := by
      apply reportSource_mono src
      intro c mc
      obtain ⟨q,mq,rfl⟩ := List.mem_map.mp mc
      apply edit.outside
      intro e
      have sep := (List.nodup_cons.mp (List.nodup_append.mp nd).2.1).1
      exact sep (List.mem_map.mpr ⟨q,List.mem_append_left _ mq,List.mem_singleton.mp e⟩)
    have path : Copy.Source u.heap (.report 9) ((p::acc).map (cell d loc)) :=
      ⟨⟨r,lk,b,l.trans dst⟩,trivial,tail⟩
    obtain ⟨t,run,result,x,y,change,done⟩ := ih (acc:=p::acc) (a.move edit)
      (by simpa [List.append_assoc] using cut) next (k.trans stop) n (top.trans ptr) path
    rw [List.append_assoc,List.singleton_append,List.map_append (f:=loc.locate),List.map_singleton]
    refine ⟨t,(whileNeq_step ne go run).mono (by simp;omega) (max_le (max_le le_rfl le_rfl)
      (max_le go.output_size go.output_size)),result,x.trans k,y.trans m,edit.thenDo change
        (List.subset_append_right ..) (List.subset_append_left ..),done⟩

def start : Step 16 10 := .seqList [.clear 8,.clear 6,
  .ifEq 12 8 .skip (.seqList [.copy 12 0,read,.copy 1 0])]

theorem start_runs (a : Routes d J loc s.heap) (eq : J.visible = pre ++ post)
    (port : s.reg 12 = front (post.map loc.locate) .nil)
    (endp : post = [] → s.reg 0 = back (J.visible.map loc.locate) .nil) :
    ∃ t, (start.toRoutine 8).Runs s t 15 s.size ∧ t.heap = s.heap ∧
      t.reg 0 = back (pre.map loc.locate) .nil ∧ t.reg 6 = .nil ∧ t.reg 8 = .nil ∧
      t.reg 10 = s.reg 10 ∧ t.reg 12 = s.reg 12 := by
  let u := (s.put 8 .nil).put 6 .nil
  cases post with
  | nil =>
    have ev : start.exec s = some u := by
      simp +decide [start,Step.seqList,Step.exec,Store.put,port,front,u]
    exact ⟨u,(Step.sound _ _ ev).1,rfl,by simp +decide [u,Store.put,endp rfl,eq]⟩
  | cons p ps =>
    obtain ⟨i,r,v,lk,_,c,rd,out⟩ := a.cut eq
    let w := u.put 0 (.ptr (loc.locate p))
    have readOK := read_exec (s:=w) (by simp [w,Store.put])
      (by simp +decide [w,u,Store.put]) lk c rd
    let t := (w.put 1 (prior r v)).put 0 (prior r v)
    have ev : start.exec s = some t := by
      simp +decide [w,u,Store.put] at readOK
      simp +decide [start,Step.seqList,Step.exec,Store.put,port,front]
      rw [readOK]
      rfl
    exact ⟨t,(Step.sound _ _ ev).1,rfl,by simp +decide [t,w,u,Store.put,out]⟩

end Arc

end DCH.Unified.Merger.GuardWindowBridge
