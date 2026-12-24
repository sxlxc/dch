module
public import DCH.Unified.Merger.TwoPhaseEngine.PinnedJobs
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.TwoPhaseEngine
open PointerMachine HeapFrame DCH.Merger
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open TieBookWrapper (Heap Row Split Name)
open DCH.JoinDelete.Physical (Directory)
open PerturbCmp PhysMergerStep Historical Overlay Filter
open scoped Classical


namespace Second.Pinned
open Fusion CertRefine DCH.Unified.JoinDelete
open FingerTree24Mut (Step)

open Cleanup
variable {S T : Finset Point} {H D : Finset Shortcut}
    {tab : CandidateTable T} {blocks old : List (HeldSegment S D tab)}
    {x : Data} {side : Bool} {τ : PerturbCmp.Params} {d : Heap}
    {rel : SiteBand S T H → SiteData → Prop} {bs : List (SiteBand S T H)}
    {zs prior : List SiteData} {base f h : Heap} {w : Word} {s : State}

theorem pack_loop
    (stack : CoalescingStack (fun j b => Ready j base x side τ b) f rel h w bs zs blocks)
    (hp : Split s.heap h d) (cur : saved s (arg 3) = w) (zero : saved s (arg 9) = .nil)
    (tape : Tape base x side τ d (saved s (cell 25)) old)
    (ret : Retained base .nil f (saved s (cell 31)) prior) :
    ∃ t g u, packLoop.Runs s t (386*bs.length+1) s.size ∧
      Split t.heap u g ∧ Tape base x side τ u (saved t (cell 25)) (blocks.reverse ++ old) ∧
      Retained base .nil g (saved t (cell 31)) (zs.reverse ++ prior) ∧
      saved t (arg 3) = .nil ∧
      ∀ i, i ≠ arg 3 → i ≠ cell 31 → i ≠ cell 25 → i ≠ pendingEq → saved t i = saved s i := by
  generalize len : bs.length = n
  induction n using Nat.strong_induction_on generalizing s h f w zs prior d blocks old bs with
  | h n ih =>
  cases stack with
  | nil =>
    subst n
    exact ⟨s,_,_,whileNeq_done (cur.trans zero.symm),swapSplit hp,tape,ret,cur,fun _ _ _ _ _ => rfl⟩
  | @ordinary h w bs zs blocks a b p z tail data _ fresh =>
    have sub : Seed.Contains f s.heap := by
      exact fun _ _ lk => hp.read (Divide.include_insert fresh _ _ _ (tail.contains _ _ lk))
    obtain ⟨v,step,_,hv,more,ptr,bank⟩ :=
      retain_runs cur zero (p:=p) (w:=w) (hp.read (Finmap.lookup_insert _)) data sub
    let row := siteRow z p (saved s (cell 31))
    have off : z.addr ∉ f := by
      intro m
      obtain ⟨_,lk⟩ := Finmap.mem_iff.mp m
      exact fresh (Finmap.mem_of_lookup_eq_some (tail.contains _ _ lk))
    have acc : Retained base .nil (f.insert z.addr row) (saved v (cell 31)) (z::prior) := by
      rw [ptr];exact .cons ret data off
    have next : Split v.heap (h.insert z.addr row) d := by
      refine ⟨?_,fun i m => hp.sep i (by simpa only [Finmap.mem_insert] using m)⟩
      rw [hv,hp.eq,← Finmap.insert_union,Finmap.insert_insert,Finmap.insert_union]
    rw [List.length_cons] at len
    obtain ⟨t,g,u,go,out,jobs,retained,last,save⟩ := ih bs.length (by omega) (tail.insert fresh row)
      next more ((bank _ (by decide) (by decide)).trans zero)
      (by rw [bank _ (by decide) (by decide)];exact tape) acc rfl
    have ne : s.reg (slot (arg 3)) ≠ s.reg (slot (arg 9)) := by
      rw [← reg_saved,← reg_saved,cur,zero];simp
    simp only [List.reverse_cons,List.append_assoc,List.singleton_append]
    exact ⟨t,g,u,(whileNeq_step ne step go).mono (by omega) (by have := step.output_size;omega),
      out,jobs,retained,last,fun i x y z k => (save i x y z k).trans (bank i x y)⟩
  | @skip h v g w raw bs zs blocks tail rows =>
    obtain ⟨batch,dis⟩ := rows.frame hp.sep
    obtain ⟨live,a,one,eq,ptr,head,bank⟩ := batch.run hp.eq cur zero
    have ne : s.reg (slot (arg 3)) ≠ s.reg (slot (arg 9)) := by
      rw [← reg_saved,← reg_saved,cur,zero];exact live
    rw [List.length_append] at len
    have pos := rows.bounds.2.2.2
    obtain ⟨t,g,u,go,out,jobs,retained,last,save⟩ := ih bs.length (by omega) tail
      (s:=a) ⟨eq,dis⟩ ptr ((bank _ (by decide) (by decide) (by decide)).trans zero)
      (old:=old) (prior:=prior) (by rw [head];exact tape)
      (by rw [bank _ (by decide) (by decide) (by decide)];exact ret) rfl
    exact ⟨t,g,u,(whileNeq_step ne one go).mono (by omega) (by have := one.output_size;omega),
      out,jobs,retained,last,fun i x y z k => (save i x y z k).trans (bank i x z k)⟩
  | @pair h v g w raw bs zs blocks j block e r tail rows data _ =>
    obtain ⟨batch,dis⟩ := rows.frame hp.sep
    obtain ⟨live,a,one,eq,ptr,head,bank⟩ := batch.run hp.eq cur zero
    obtain ⟨mem,fresh⟩ := rows.bounds.2.1 j rfl
    let row := j.packed w (saved s (cell 25))
    have next : Split a.heap g (d.insert j.addr row) := by
      apply swapSplit
      change a.heap = (g ∪ d).insert j.addr row at eq
      exact ⟨by rw [eq,rows_union_comm dis,Finmap.insert_union],
        rows_disjoint_insert_left (rows_disjoint_comm dis) fresh⟩
    have acc : Tape base x side τ (d.insert j.addr row) (saved a (cell 25)) (block::old) := by
      rw [head];exact .cons tape data (hp.sep _ mem)
    have ne : s.reg (slot (arg 3)) ≠ s.reg (slot (arg 9)) := by
      rw [← reg_saved,← reg_saved,cur,zero];exact live
    rw [List.length_append] at len
    have pos := rows.bounds.2.2.2
    obtain ⟨t,g,u,go,out,jobs,retained,last,save⟩ := ih bs.length (by omega) tail next ptr
      ((bank _ (by decide) (by decide) (by decide)).trans zero) acc (prior:=prior)
      (by rw [bank _ (by decide) (by decide) (by decide)];exact ret) rfl
    simp only [List.reverse_cons,List.append_assoc,List.singleton_append]
    exact ⟨t,g,u,(whileNeq_step ne one go).mono (by omega) (by have := one.output_size;omega),
      out,jobs,retained,last,fun i x y z k => (save i x y z k).trans (bank i x z k)⟩

end Second.Pinned
end DCH.Unified.Merger.TwoPhaseEngine
