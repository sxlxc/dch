module
public import DCH.Unified.Merger.PhysMergerFinal.Reverse.Packed
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Start.Reverse
open PointerMachine HeapFrame DCH.Merger
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open TieBookWrapper (Heap Row Name Split)
open PerturbCmp PhysMergerStep Overlay Filter ColumnRay MergerBands TwoPhaseEngine
open scoped Classical
open Fusion CertRefine ArchiveWindow
open DCH.Unified.JoinDelete Cleanup

open FingerTree24Mut (Step)
open Second.Direction (Keeps bit)
variable {S T : Finset Point} {H D : Finset Shortcut} {tab : CandidateTable T}
    {blocks old : List (HeldSegment S D tab)} {x : Data} {side : Bool} {τ : Params}
    {d f h base : Heap} {s t : State} {bs : List (SiteBand S T H)}
    {w : Word} {zs prior : List SiteData} {pins : List ℕ}

open Second.Direction (bitOf first along)
variable {rel : SiteBand S T H → SiteData → Prop} {oldPins : List ℕ}

theorem marked_loop
    (stack : Stack (fun j b => Rooted j base x side τ b) f rel h w bs zs blocks pins)
    (hp : Split s.heap h d) (cur : saved s (arg 3) = w) (zero : saved s (arg 9) = .nil)
    (tape : Packed base x side τ d (saved s (cell 25)) old oldPins)
    (ret : Kept base f (saved s (cell 31)) prior) :
    ∃ t g u, scan.Runs s t (397*bs.length+1) s.size ∧
      Split t.heap u g ∧ Packed base x side τ u (saved t (cell 25)) (blocks.reverse ++ old) (pins ++ oldPins) ∧
      Kept base g (saved t (cell 31)) (zs.reverse ++ prior) ∧
      saved t (arg 3) = .nil ∧
      Keeps s t ∧ bit t = bitOf bs (bit s) := by
  generalize len : bs.length = n
  induction n using Nat.strong_induction_on generalizing s h f w zs prior d blocks old bs pins oldPins with
  | h n ih =>
  cases stack with
  | nil =>
    subst n
    exact ⟨s,_,_,whileNeq_done (cur.trans zero.symm),swapSplit hp,tape,ret,cur,fun _ _ => rfl,rfl⟩
  | @ordinary h w bs zs blocks pins a b p z tail data _ fresh =>
    have off : z.addr ∉ f := by
      intro m
      obtain ⟨_,lk⟩ := Finmap.mem_iff.mp m
      exact fresh (Finmap.mem_of_lookup_eq_some (tail.contains _ _ lk))
    obtain ⟨v,step,hv,more,ptr,nil,hold,kept,flag⟩ :=
      ordinary cur zero (p:=p) (w:=w) (hp.read (Finmap.lookup_insert _))
    let row := siteRow z p (saved s (cell 31))
    have acc : Kept base (f.insert z.addr row) (saved v (cell 31)) (z::prior) := by
      rw [ptr];exact .cons ret data off
    have next : Split v.heap (h.insert z.addr row) d := by
      refine ⟨?_,fun i m => hp.sep i (by simpa only [Finmap.mem_insert] using m)⟩
      rw [hv,hp.eq,← Finmap.insert_union,Finmap.insert_insert,Finmap.insert_union]
    rw [List.length_cons] at len
    obtain ⟨t,g,u,go,out,jobs,retained,last,back,save⟩ := ih bs.length (by omega) (tail.insert fresh row)
      next more nil (old:=old) (oldPins:=oldPins) (by rw [hold];exact tape) acc rfl
    have ne : s.reg (slot (arg 3)) ≠ s.reg (slot (arg 9)) := by
      rw [← reg_saved,← reg_saved,cur,zero];simp
    simp only [List.reverse_cons,List.append_assoc,List.singleton_append]
    refine ⟨t,g,u,(whileNeq_step ne step go).mono (by omega) (by have := step.output_size;omega),
      out,jobs,retained,last,kept.trans back,?_⟩
    rw [save,flag,bitOf,bitOf]
    obtain ⟨ys,eq,_⟩ := tail.sweep_spec
    change first _ _ = first (sweep bs none [.ordinary (.normal a b)]) _
    rw [eq,eq,List.append_nil,along]
    rfl
  | @skip h v g w raw bs zs blocks pins tail rows =>
    have dis := (rows.frame hp.sep).2
    obtain ⟨live,a,one,eq,ptr,head,nil,held,kept,flag⟩ := Reverse.reverse rows hp cur zero tape.tape
    have ne : s.reg (slot (arg 3)) ≠ s.reg (slot (arg 9)) := by
      rw [← reg_saved,← reg_saved,cur,zero];exact live
    rw [List.length_append] at len
    have pos := rows.bounds.2.2.2
    obtain ⟨t,g,u,go,out,jobs,retained,last,back,save⟩ := ih bs.length (by omega) tail
      (s:=a) ⟨eq,dis⟩ ptr nil
      (old:=old) (oldPins:=oldPins) (prior:=prior) (by rw [head];exact tape)
      (by rw [held];exact ret) rfl
    refine ⟨t,g,u,(whileNeq_step ne one go).mono (by omega) (by have := one.output_size;omega),
      out,jobs,retained,last,kept.trans back,?_⟩
    rw [save,flag,bitOf,bitOf,tail.skip_sweep rows];rfl
  | @pair h v g w raw bs zs blocks pins j block e r tail rows data _ =>
    have dis := (rows.frame hp.sep).2
    obtain ⟨live,a,one,eq,ptr,head,nil,held,kept,flag⟩ := Reverse.reverse rows hp cur zero tape.tape
    obtain ⟨mem,fresh⟩ := rows.bounds.2.1 j rfl
    let row := j.packed w (saved s (cell 25))
    have next : Split a.heap g (d.insert j.addr row) := by
      apply swapSplit
      change a.heap = (g ∪ d).insert j.addr row at eq
      exact ⟨by rw [eq,rows_union_comm dis,Finmap.insert_union],
        rows_disjoint_insert_left (rows_disjoint_comm dis) fresh⟩
    have acc : Packed base x side τ (d.insert j.addr row) (saved a (cell 25)) (block::old) (pinsFor j ++ oldPins) := by
      rw [head];exact .cons tape data (hp.sep _ mem)
    have ne : s.reg (slot (arg 3)) ≠ s.reg (slot (arg 9)) := by
      rw [← reg_saved,← reg_saved,cur,zero];exact live
    rw [List.length_append] at len
    have pos := rows.bounds.2.2.2
    obtain ⟨t,g,u,go,out,jobs,retained,last,back,save⟩ := ih bs.length (by omega) tail next ptr
      nil acc (prior:=prior)
      (by rw [held];exact ret) rfl
    simp only [List.reverse_cons,List.append_assoc,List.singleton_append]
    refine ⟨t,g,u,(whileNeq_step ne one go).mono (by omega) (by have := one.output_size;omega),
      out,jobs,retained,last,kept.trans back,?_⟩
    rw [save,flag,bitOf,bitOf,rows.pair_sweep]
    obtain ⟨ys,es,_⟩ := tail.sweep_spec
    rw [es,es,List.append_nil,along]
    rfl

theorem pack_all
    (stack : Stack (fun j b => Rooted j f x side τ b) f rel s.heap (saved s (arg 3)) bs zs blocks pins)
    (zero : saved s (arg 9) = .nil) (start : saved s (cell 31) = .nil) :
    ∃ t g u, routine.Runs s t (397*bs.length+3) s.size ∧
      DisjointCoreTwoPhase.Hardware.Audited routine s t (397*bs.length+3) s.size ∧
      Split t.heap u g ∧ Packed g x side τ u (saved t (cell 25)) blocks.reverse pins ∧
      Kept f g (saved t (cell 31)) zs.reverse ∧
      saved t (arg 3) = .nil ∧ Keeps s t ∧ bit t = first (ArchiveWindow.interiorBands bs.reverse) (bit s) := by
  let u := s.put (slot (cell 25)) .nil
  have one : (rClear (slot (cell 25))).Runs s u 1 s.size :=
    rClear_runs _ _
  have keep (k : Fin R_core) (d : k.val ≠ (cell 25).val) : saved u k = saved s k :=
    Function.update_of_ne (slots_ne d) ..
  have acc : Kept f f (saved u (cell 31)) [] := by
    rw [keep _ (by decide),start];exact .nil
  have part : Split u.heap s.heap ∅ := ⟨Finmap.union_empty.symm,rows_disjoint_comm (TieBookWrapper.emptySep _)⟩
  have tape : Packed (tab:=tab) (S:=S) (D:=D) f x side τ ∅ (saved u (cell 25)) [] [] := by
    rw [reg_saved];simp [u,Store.put];exact .nil
  obtain ⟨t,g,d,go,split,rows,out,stop,fixed,save⟩ := marked_loop stack part (keep _ (by decide))
    ((keep _ (by decide)).trans zero) tape acc
  simp only [List.append_nil] at out rows
  have run : routine.Runs s t (397*bs.length+3) s.size :=
    (Routine.seq_runs (port 27) one go).mono (by omega) (max_le le_rfl le_rfl)
  refine ⟨t,g,d,run,Hardware.audited run,split,rows.mono out.rows.1,out,stop,?_,?_⟩
  · refine Keeps.trans (t:=u) ?_ fixed
    rintro i (rfl|rfl|rfl) <;> exact keep _ (by decide)
  have change : bit u = bit s := by rw [bit,bit,keep _ (by decide)]
  rw [save,change,bitOf]
  have shape := congrArg Prod.snd (scanBands_spec bs.reverse)
  rw [List.reverse_reverse] at shape
  exact congrArg (fun a => first a (bit s)) shape

end DCH.Unified.Merger.PhysMergerFinal.Start.Reverse
