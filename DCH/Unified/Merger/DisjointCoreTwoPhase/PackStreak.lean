module
public import DCH.Unified.Merger.DisjointCoreTwoPhase.PendingRows
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreTwoPhase.Fusion
open PointerMachine HeapFrame DCH.Merger DisjointCore DisjointCoreFront CertRefine
open TieBookWrapper (Heap Row Split)
open FingerTree24Mut (Step)
open DCH.Unified.JoinDelete Cleanup
open scoped Classical

/-- The high equality and its temporary cut, followed by any number of
cut-only rows and either the low equality or an archive boundary. -/
inductive Streak : Heap → Word → ℕ → Heap → Word → Option BandJob → Prop
  | mk {i h f v hi cut n g w job}
      (fresh : i ∉ h) (own : isolated cut .nil) (part : Split h (descriptor cut .nil) f)
      (more : PendingRows hi f v n g w job) :
      Streak (h.insert i (rightHalf i cut hi v)) (.ptr i) n g w job

variable {s : State} {g h f : Heap} {w v : Word} {hi cut : BoundRec}
    {i n : ℕ} {job : Option BandJob}

theorem Streak.frame (a : Streak h v n g w job) (sep : h.Disjoint f) :
    Streak (h ∪ f) v n (g ∪ f) w job ∧ g.Disjoint f := by
  cases a with
  | @mk i h d v hi cut n g w job fresh own part more =>
    have off := sep i (Finmap.mem_insert.mpr (.inl rfl))
    obtain ⟨hp,dis⟩ := split_more (f:=f) part (fun k m => sep k (Finmap.mem_insert.mpr (.inr m)))
    obtain ⟨next,away⟩ := more.frame dis
    rw [← Finmap.insert_union]
    exact ⟨.mk (by simp [fresh,off]) own hp next,away⟩

theorem half_branch {r : TieBookWrapper.Row} {x y : ℕ} {t : State} {k : ℕ}
    (cur : saved s (arg 3) = .ptr i) (zero : saved s (arg 9) = .nil)
    (lk : s.heap.lookup i = some r) (tag : r 7 = .ptr x) (marker : r 8 = .ptr y)
    (diff : i ≠ x)
    (go : (if y = x then dropLeft else beginPair).Runs
      (taggedState s (.ptr x) (.ptr y)) t k s.size) :
    packBody.Runs s t (k+8) s.size := by
  let a := s.put (port 0) (.ptr x)
  let b := taggedState s (.ptr x) (.ptr y)
  have bank : saved a = saved s := by funext j;exact Function.update_of_ne (apart _ _) ..
  have ptr : saved b = saved s := taggedState_saved ..
  have ne : a.reg (port 0) ≠ a.reg (slot (arg 9)) := by
    rw [← reg_saved,bank,zero];simp [a,Store.put]
  have off : a.reg (port 0) ≠ a.reg (slot (arg 3)) := by
    rw [← reg_saved,bank,cur];simp [a,Store.put,Ne.symm diff]
  have hit : b.reg (port 1) ≠ b.reg (slot (arg 9)) := by
    rw [← reg_saved,ptr,zero];simp [b,taggedState,Store.put]
  have test : halfJob.Runs b t (k+1) s.size := by
    by_cases e : y = x
    · rw [ite_eq_left e] at go
      exact (ifEq_true (show b.reg (port 1) = b.reg (port 0) by
        simp +decide [b,taggedState,Store.put,e]) go).mono le_rfl (max_le le_rfl le_rfl)
    rw [ite_eq_right e] at go
    exact (ifEq_false (show b.reg (port 1) ≠ b.reg (port 0) by
      simp +decide [b,taggedState,Store.put,e]) go).mono le_rfl (max_le le_rfl le_rfl)
  have one := rRead_runs s (slot (arg 3)) 7 (port 0) cur lk
  have two := rRead_runs a (slot (arg 3)) 8 (port 1) ((congrFun bank _).trans cur)
    (show a.heap.lookup i = _ from lk)
  rw [tag] at one
  rw [marker] at two
  have next : classifyJob.Runs a t (k+4) s.size := (Routine.seq_runs (port 27) two
    (ifEq_false (P:=pushBandJob.toRoutine (port 27)) hit test)).mono (by omega)
      (by change max s.size (max s.size s.size) ≤ _;omega)
  exact (Routine.seq_runs (port 27) one (ifEq_false (P:=regularBody) ne
    (ifEq_false (P:=discardCuts) off next))).mono (by omega)
      (by change max s.size (max s.size (max s.size s.size)) ≤ _;omega)

theorem Streak.run (rows : Streak h v n g w job) (eq : s.heap = h)
    (cur : saved s (arg 3) = v) (zero : saved s (arg 9) = .nil) :
    ∃ t, packBody.Runs s t (382*n+192) s.size ∧
      PackedAt s t (packedHeap g w (saved s (cell 25)) job) w (packedHead (saved s (cell 25)) job) := by
  cases rows with
  | @mk i h f v hi cut n g w job fresh own part more =>
    have b : i ≠ cut.addr := by
      intro e
      apply fresh
      rw [part.eq,e]
      simp [descriptor,single]
    let u := taggedState s (.ptr cut.addr) (.ptr i)
    have bank : saved u = saved s := taggedState_saved ..
    obtain ⟨a,one,hp,pos,key,next,save⟩ := saveEnd_runs (s:=u) ((congrFun bank _).trans cur) fresh eq
    obtain ⟨r,two,heap,keep⟩ := releaseEnd_runs pos own (hp.symm ▸ part)
    have fixed (j) (d : j ≠ arg 3) (k : j ≠ pendingEq) : saved r j = saved s j :=
      (congrFun keep j).trans ((save j d k).trans (congrFun bank j))
    obtain ⟨t,three,out⟩ := more.run heap ⟨by rw [keep,next],
      (fixed _ (by decide) (by decide)).trans zero,by rw [keep,key]⟩
    rw [fixed _ (by decide) (by decide)] at out
    have lk : s.heap.lookup i = some (rightHalf i cut hi v) := by rw [eq];exact Finmap.lookup_insert _
    have run : beginPair.Runs u t (382*n+184) s.size :=
      (Routine.seq_runs (port 27) one (Routine.seq_runs (port 27) two three)).mono (by omega)
        (max_le le_rfl (max_le one.output_size (two.output_size.trans one.output_size)))
    exact ⟨t,half_branch (x:=cut.addr) (y:=i) cur zero lk rfl rfl b (by rw [ite_eq_right b];exact run),
      out.before fixed⟩

end DCH.Unified.Merger.DisjointCoreTwoPhase.Fusion
