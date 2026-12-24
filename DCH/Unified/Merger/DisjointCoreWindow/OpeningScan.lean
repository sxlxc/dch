module
public import DCH.Unified.Merger.DisjointCoreWindow.OpeningBatch
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreWindow.Opening
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront PerturbCmp
open TieBookWrapper (Heap Row Split Name volume)
open scoped Classical
open FingerTree24Mut (Step)
open PacketSite
open Cursor (At keys)
open SplitterFast (fastSplitter K_step)
open FingerTree24SplitJoin (Rep)

variable {s t : Mem} {d : Bool} {zs : List SiteData} {n : ℕ}

def scan (d : Bool) : ℕ → Routine R_win 10
  | 0 => .skip _ _
  | n+1 => ifEq (win 4) (Handoff.cell 9) (.skip _ _)
    (.seq (win 8) (one d n) (scan d n))

theorem cell_high (i) : 40 ≤ (Handoff.cell i).val := by
  simp only [Handoff.cell,CertRefine.Color.R,SymbolicApply.MarkRegs]
  omega

theorem scan_runs (input : Queue s.heap d zs) (small : zs.length ≤ n)
    (zero : s.reg (Handoff.cell 9) = .nil) (cur : s.reg (win 4) = first zs) :
    ∃ t ys m gone, (scan d n).Runs s t (83*n) s.size ∧ High s t ∧
      Batch t.heap (ends s) n zs ys m gone ∧ Effect s.heap t.heap zs gone := by
  induction n generalizing s zs with
  | zero =>
    obtain rfl : zs = [] := by simpa using small
    exact ⟨s,[],0,∅,Routine.skip_runs _,fun _ _ => rfl,.nil _,by simp,
      fun _ _ => rfl,by simp,fun _ _ _ => rfl⟩
  | succ n ih =>
    cases zs with
    | nil =>
      have eq : s.reg (win 4) = s.reg (Handoff.cell 9) := cur.trans zero.symm
      refine ⟨s,[],0,∅,?_,fun _ _ => rfl,.nil _,by simp,fun _ _ => rfl,by simp,fun _ _ _ => rfl⟩
      rw [scan]
      exact (ifEq_true eq (Routine.skip_runs s)).mono (by omega) (by simp)
    | cons z zs =>
      have pos : s.reg (win 4) = .ptr z.addr := cur
      have ne : s.reg (win 4) ≠ s.reg (Handoff.cell 9) := by simp [pos,zero]
      obtain ⟨u,y,m,a,oneRun,keep,next,ch,placed,log⟩ := one_runs input.ready pos n
      rw [(input.sites _ List.mem_cons_self).1] at oneRun
      obtain ⟨t,ys,k,b,tail,high,more,rest⟩ := ih (input.advance log) (by simpa using small)
        ((keep _ (le_trans (by decide) (cell_high 9))).trans zero) next
      rw [keep.ends_eq] at more
      have nextEq : first ys = first zs := congrArg front more.addresses
      rw [← nextEq] at placed
      have sep := (List.nodup_append.mp input.unique).2.2
      refine ⟨t,y::ys,m+k,a ∪ b,?_,fun i hi => (high i hi).trans (keep i hi),
        .cons ch (placed.move fun i hit => rest.keep i fun e => sep i ((ch.ids i).mp hit).1 i e rfl)
          more,log.join rest⟩
      rw [scan]
      exact (ifEq_false ne (Routine.seq_runs (win 8) oneRun tail)).mono (by omega)
        (max_le le_rfl (max_le le_rfl oneRun.output_size))

def save : Step R_win 10 := .seqList [.copy (win 0) (win 37),.copy (win 20) (win 38),
  .copy (win 21) (win 39),.copy (win 0) (win 4)]

def recover : Step R_win 10 := .seqList [.copy (win 37) (win 0),.copy (win 38) (win 20),
  .copy (win 39) (win 21)]

def loop (d : Bool) : Routine R_win 10 := .seq (win 8) (save.toRoutine (win 8))
  (.seq (win 8) (scan d 32) (recover.toRoutine (win 8)))

structure Preserved (s t : Mem) : Prop where
  head : t.reg (win 0) = s.reg (win 0)
  left : t.reg (win 20) = s.reg (win 20)
  right : t.reg (win 21) = s.reg (win 21)
  saved : ∀ i, t.reg (Handoff.cell i) = s.reg (Handoff.cell i)

theorem loop_runs (input : Queue s.heap d zs) (small : zs.length ≤ 32)
    (zero : s.reg (Handoff.cell 9) = .nil) (cur : s.reg (win 0) = first zs) :
    ∃ t ys m gone, (loop d).Runs s t 2670 s.size ∧ Preserved s t ∧
      Batch t.heap (ends s) 32 zs ys m gone ∧ Effect s.heap t.heap zs gone := by
  let u := (((s.put (win 37) (s.reg (win 0))).put (win 38) (s.reg (win 20))).put
    (win 39) (s.reg (win 21))).put (win 4) (s.reg (win 0))
  have saveRun : (save.toRoutine (win 8)).Runs s u 7 s.size := (Step.sound _ _ rfl).1
  have same (i : Fin R_win) (hi : 40 ≤ i.val) : u.reg i = s.reg i := by
    have diff (j : Fin 124) (lt : j.val < 40) : i ≠ win j := fun e =>
      (Nat.not_le_of_lt lt) (show 40 ≤ (win j).val from e ▸ hi)
    simp +decide [u,Store.put,diff]
  obtain ⟨v,ys,m,gone,run,high,batch,log⟩ := scan_runs (s:=u) input small
    ((same _ (cell_high _)).trans zero) cur
  let t := ((v.put (win 0) (v.reg (win 37))).put (win 20) (v.reg (win 38))).put
    (win 21) (v.reg (win 39))
  have done : (recover.toRoutine (win 8)).Runs v t 5 v.size := (Step.sound _ _ rfl).1
  have table : ends u = ends s := by
    have big (j i) : 40 ≤ (slot j i).val := by simp only [slot,CertRefine.Color.R];omega
    funext j;simp only [ends,same _ (big _ _)]
  rw [table] at batch
  refine ⟨t,ys,m,gone,(Routine.seq_runs (win 8) saveRun
    (Routine.seq_runs (win 8) run done)).mono le_rfl
      (max_le le_rfl (max_le le_rfl run.output_size)),⟨high (win 37) le_rfl,
      high (win 38) (by decide),high (win 39) (by decide),?_⟩,batch,log⟩
  intro i
  have hi := cell_high i
  refine Eq.trans ?_ ((high _ (by omega)).trans (same _ hi))
  simp +decide [t,Store.put,Handoff.off]

end DCH.Unified.Merger.DisjointCoreWindow.Opening
