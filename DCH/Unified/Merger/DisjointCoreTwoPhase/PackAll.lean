module
public import DCH.Unified.Merger.DisjointCoreTwoPhase.PackedSpan
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreTwoPhase
open PointerMachine HeapFrame DCH.Merger DisjointCore DisjointCoreFront CertRefine
open TieBookWrapper (Heap Row Split)
open SplitterFast (fastSplitter)
open scoped Classical

open DCH.Unified.JoinDelete
open FingerTree24Mut (Step)
namespace Fusion
open Engine

def PackPreserved (s t : State) :=
  ∀ i : Fin R_core, 10 ≤ i.val → i ≠ cell 25 → i ≠ cell 31 → saved t i = saved s i

theorem packLoop_runs {s : State} {base f h d : Heap} {start : Word}
    {zs old jobs kept prior : List SiteData}
    {js : List Job} {x : Word} {rs priorSpans : List ReverseSpan}
    (rows : Mixed f h x zs jobs kept) (part : Split s.heap h d)
    (cur : saved s (arg 3) = x) (zero : saved s (arg 9) = .nil)
    (tape : Tape d (saved s (cell 25)) js) (paths : ∀ j ∈ js, Job.ready j f)
    (acc : Retained base start f (saved s (cell 31)) prior)
    (credit_ : credit js ≤ archiveReserve old) (items : old.Forall₂ Represents js)
    (spans : jobs.Forall₂ (AvailableSpan f) rs) (fronts : priorSpans.Forall₂ PackedSpan js) :
    ∃ t ks g, packLoop.Runs s t (110*zs.length+1) s.size ∧ t.size = s.size ∧
      saved t (arg 3) = .nil ∧
      TapeAt t ⟨[],jobs.reverse ++ old,0,0⟩ g ks ∧
      Retained base start g (saved t (cell 31)) (kept.reverse ++ prior) ∧
      (jobs.reverse ++ old).Forall₂ Represents ks ∧ (rs.reverse ++ priorSpans).Forall₂ PackedSpan ks ∧ PackPreserved s t := by
  induction zs generalizing s f h d x js jobs kept old prior rs priorSpans with
  | nil =>
    cases rows
    cases spans
    exact ⟨s,js,_,whileNeq_done (cur.trans zero.symm),rfl,cur,
      ⟨⟨_,tape,swapSplit part⟩,paths,credit_⟩,acc,items,fronts,fun _ _ _ _ => rfl⟩
  | cons z zs ih =>
  cases rows with
  | @pass h w p _ jobs kept _ tail data fresh =>
    have sub : Seed.Contains f s.heap := fun _ _ lk =>
      part.read (Divide.include_insert fresh _ _ _ (tail.contains _ _ lk))
    obtain ⟨v,step,sz,hp,more,ptr,bank⟩ :=
      retain_runs cur zero (part.read (Finmap.lookup_insert _)) data sub
    let row := siteRow z p (saved s (cell 31))
    have off : z.addr ∉ f := by
      intro m
      obtain ⟨r,lk⟩ := Finmap.mem_iff.mp m
      exact fresh (Finmap.mem_of_lookup_eq_some (tail.contains _ _ lk))
    have next : Split v.heap (h.insert z.addr row) d := by
      refine ⟨?_,fun i m => part.sep i (by simpa only [Finmap.mem_insert] using m)⟩
      rw [hp,part.eq,← Finmap.insert_union,Finmap.insert_insert,Finmap.insert_union]
    have savedRows : Retained base start (f.insert z.addr row) (saved v (cell 31)) (z::prior) :=
      by rw [ptr];exact .cons acc data off
    obtain ⟨t,ks,g,run,size,last,layout,ret,rep,aligned,save⟩ := ih (tail.insert fresh row) next more
      ((bank _ (by decide) (by decide)).trans zero)
      (by rw [bank _ (by decide) (by decide)];exact tape)
      (fun _ m => (paths _ m).mono (Divide.include_insert off row)) savedRows credit_ items
      (available_mono spans (Divide.include_insert off row)) fronts
    have ne : s.reg (slot (arg 3)) ≠ s.reg (slot (arg 9)) := by
      rw [← reg_saved,← reg_saved,cur,zero];simp
    simp only [List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons]
    refine ⟨t,ks,g,(whileNeq_step ne step run).mono (by omega) (by omega),by omega,
      last,layout,ret,rep,aligned,?_⟩
    intro i hi c n
    exact (save i hi c n).trans (bank i (by intro e;rw [e] at hi;exact (by decide : ¬10 ≤ (arg 3).val) hi) n)
  | @join h w p _ jobs kept _ _ c tail tree len _ _ sep fresh _ =>
    cases spans with
    | @cons _ r _ _ avail spans =>
    obtain ⟨src,sorted,path⟩ := avail
    obtain ⟨split,diff,dis⟩ := split_pack part sep fresh
    let b₀ := view s z.handle (.scalar 2)
    have bank : saved b₀ = saved s := view_saved ..
    have sub : Seed.Contains h b₀.heap := fun _ _ lk => (swapSplit split).read lk
    obtain ⟨u,one,heap,span,at_,nil,fixed⟩ := readSpan_runs (s:=b₀)
      (src.mono tail.contains) sub ((congrFun bank _).trans cur)
      (p:=p) (w:=w) (part.read (Finmap.lookup_insert _)) sorted (path.mono tail.contains)
    change u.heap = s.heap at heap
    have sz : u.size = s.size := congrArg (fun h : Heap => h.keys.card) heap
    rw [bank] at at_ nil fixed
    obtain ⟨v,j,two,size,more,layout,l,b,it,vs,lo,hi,fst,stop,left,right,keep⟩ :=
      pack_tape (p:=p) (a:=⟨[],z::old,0,0⟩) (at_.trans cur) tree len span
        (heap.symm ▸ split) diff dis (by rw [fixed _ (by decide)];exact tape)
        (fun j m => (paths j m).mono tail.contains) rfl credit_
    obtain ⟨k,packed,sp⟩ := layout.rows
    have ready : ∀ e ∈ j::js, Job.ready e f := by
      intro e m
      rcases List.mem_cons.mp m with rfl|m
      · rw [Job.ready,vs,fst,stop];exact path
      exact paths e m
    have ptr := (keep (cell 31) (by decide) (by decide)).trans (fixed _ (by decide))
    obtain ⟨t,ks,out,run,ts,end_,done_,ret,rep,aligned,save⟩ := ih tail (swapSplit sp) more
      ((keep _ (by decide) (by decide)).trans (nil.trans zero)) packed ready (ptr.symm ▸ acc)
      (old:=z::old) layout.transfer (.cons ⟨l,b,it⟩ items) spans
      (.cons ⟨vs,lo,hi,fst,stop,left,right⟩ fronts)
    have step : consumeJoined.Runs b₀ v 93 s.size :=
      (Routine.seq_runs (port 27) one two).mono le_rfl (max_le le_rfl one.output_size)
    have ne : s.reg (slot (arg 3)) ≠ s.reg (slot (arg 9)) := by
      rw [← reg_saved,← reg_saved,cur,zero];simp
    simp only [List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons]
    refine ⟨t,ks,out,(whileNeq_step ne (joined_view cur zero part tree fresh step) run).mono (by omega) (by omega),by omega,
      end_,done_,ret,rep,aligned,?_⟩
    intro j hj x n
    exact (save j hj x n).trans ((keep j (by intro e;rw [e] at hj;exact (by decide : ¬10 ≤ (arg 3).val) hj) x).trans
      (fixed j hj))

end Fusion

open Fusion Engine

theorem packAllRoutine_runs {s : State} {f : Heap} {a : Phase.Queue}
    (rows : JoinedList f s.heap (saved s (arg 3)) a.done)
    (zero : saved s (arg 9) = .nil) :
    ∃ t js, packAllRoutine.Runs s t (110*js.length+3) s.size ∧
      t.size = s.size ∧ TapeAt t a f js ∧ a.done.reverse.Forall₂ Represents js := by
  let u := s.put (slot (cell 25)) .nil
  have one : ((Step.clear (slot (cell 25)) : Step R_tp 10).toRoutine (port 27)).Runs s u 1 s.size :=
    (Step.sound _ _ rfl).1
  have keep (k : Fin R_core) (d : k.val ≠ (cell 25).val) : saved u k = saved s k :=
    Function.update_of_ne (slots_ne d) ..
  have part : Split u.heap s.heap ∅ := ⟨Finmap.union_empty.symm,rows_disjoint_comm (TieBookWrapper.emptySep _)⟩
  have tape : Tape ∅ (saved u (cell 25)) [] := by rw [reg_saved];simp [u,Store.put];exact .nil
  obtain ⟨_,spans⟩ := rows.mixed.available
  obtain ⟨t,js,g,go,sz,_,out,ret,rep,_⟩ := packLoop_runs (old:=[]) rows.mixed part
    (keep _ (by decide)) ((keep _ (by decide)).trans zero) tape
    (by simp) .nil le_rfl .nil spans .nil
  generalize e : saved t (cell 31) = w at ret
  cases ret
  rw [List.append_nil] at rep
  have len := rep.length_eq
  rw [List.length_reverse] at len
  refine ⟨t,js,?_,?_,⟨out.rows,out.paths,by simpa [archiveReserve] using out.transfer⟩,rep⟩
  · exact (Routine.seq_runs (port 27) one go).mono (by omega) (max_le le_rfl le_rfl)
  exact sz

end DCH.Unified.Merger.DisjointCoreTwoPhase
