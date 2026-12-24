module
public import DCH.Unified.Merger.DisjointCoreTwoPhase.PendingCuts
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreTwoPhase.Fusion
open PointerMachine HeapFrame DCH.Merger DisjointCore DisjointCoreFront CertRefine
open TieBookWrapper (Heap Row Split)
open FingerTree24Mut (Step)
open DCH.Unified.JoinDelete Cleanup
open scoped Classical

/-- All headers between a saved endpoint and its partner (or a barrier).
The surviving heap excludes the header that will be put on the job tape. -/
inductive PendingRows : BoundRec → Heap → Word → ℕ → Heap → Word → Option BandJob → Prop
  | stop {hi h g w} (bar : Barrier g w) (own : isolated hi .nil)
      (part : Split h (descriptor hi .nil) g) : PendingRows hi h w 0 g w none
  | pair {j : BandJob} {cut h g w} (right : j.startR = .ptr j.hi.vertex.addr)
      (fresh : j.addr ∉ g) (lo : g.lookup j.lo.addr = some (boundRow j.lo))
      (hi : g.lookup j.hi.addr = some (boundRow j.hi)) (own : isolated cut .nil)
      (part : Split h (descriptor cut .nil) (g.insert j.addr (j.leftHalf cut w))) :
      PendingRows j.hi h (.ptr j.addr) 0 g w (some j)
  | cuts {hi h d f z p v n g w job} (part : Split h d f) (rows : Cuts d z p v)
      (tail : PendingRows hi f v n g w job) :
      PendingRows hi h (.ptr z.addr) (n+1) g w job

def packedHeap (g : Heap) (w next : Word) : Option BandJob → Heap
  | none => g
  | some j => g.insert j.addr (j.packed w next)

def packedHead (next : Word) : Option BandJob → Word
  | none => next
  | some j => .ptr j.addr

variable {s : State} {h f g : Heap} {w v : Word} {hi : BoundRec}
    {job : Option BandJob} {n : ℕ}

theorem PendingRows.run (rows : PendingRows hi h v n g w job)
    (hp : s.heap = h) (cur : Cursor s v hi) :
    ∃ t, pendingLoop.Runs s t (382*n+102) s.size ∧
      PackedAt s t (packedHeap g w (saved s (cell 25)) job) w (packedHead (saved s (cell 25)) job) := by
  induction rows generalizing s with
  | stop bar own part => exact pending_stop cur bar own (hp.symm ▸ part)
  | @pair j cut h g w right fresh lo hi own part =>
    have diff : j.addr ≠ j.lo.addr := fun e => fresh (e.symm ▸ Finmap.mem_of_lookup_eq_some lo)
    obtain ⟨t,go,out⟩ := pending_pair cur right diff own (hp.symm ▸ part)
      (Finmap.lookup_insert _) (Divide.include_insert fresh _ _ _ hi)
    rw [Finmap.insert_insert] at out
    exact ⟨t,go,out⟩
  | @cuts hi h d f z p v n g w job part data _ ih =>
    obtain ⟨u,one,eq,next,bank⟩ := pending_cut cur (hp.symm ▸ part) data
    obtain ⟨t,two,out⟩ := ih eq next
    rw [bank _ (by decide)] at out
    have ne : s.reg (slot pendingEq) ≠ s.reg (slot (arg 9)) := by
      rw [← reg_saved,← reg_saved,cur.pending,cur.zero];simp
    exact ⟨t,(whileNeq_step ne one two).mono (by omega) (by have := one.output_size;omega),
      out.before (fun i a _ => bank i a)⟩

theorem split_more {d : Heap} (part : Split h d g) (sep : h.Disjoint f) :
    Split (h ∪ f) d (g ∪ f) ∧ g.Disjoint f := by
  rw [part.eq] at sep ⊢
  obtain ⟨a,b⟩ := rows_disjoint_union_left.mp sep
  exact ⟨⟨Finmap.union_assoc,rows_disjoint_union_right.mpr ⟨part.sep,a⟩⟩,b⟩

theorem PendingRows.frame (rows : PendingRows hi h v n g w job) (sep : h.Disjoint f) :
    PendingRows hi (h ∪ f) v n (g ∪ f) w job ∧ g.Disjoint f := by
  induction rows with
  | stop bar own part =>
    obtain ⟨hp,dis⟩ := split_more part sep
    refine ⟨.stop ?_ own hp,dis⟩
    rcases bar with rfl|⟨i,r,rfl,lk,tag⟩
    · exact .inl rfl
    exact .inr ⟨i,r,rfl,TieBookWrapper.leftRead lk,tag⟩
  | @pair j cut h g w right fresh lo hi own part =>
    obtain ⟨hp,dis⟩ := split_more part sep
    have off := dis j.addr (Finmap.mem_insert.mpr (.inl rfl))
    rw [← Finmap.insert_union] at hp
    exact ⟨.pair right (by simp [fresh,off]) (TieBookWrapper.leftRead lo)
      (TieBookWrapper.leftRead hi) own hp,fun i m => dis i (Finmap.mem_insert.mpr (.inr m))⟩
  | cuts part data _ ih =>
    obtain ⟨hp,dis⟩ := split_more part sep
    obtain ⟨more,off⟩ := ih dis
    exact ⟨.cuts hp data more,off⟩

end DCH.Unified.Merger.DisjointCoreTwoPhase.Fusion
