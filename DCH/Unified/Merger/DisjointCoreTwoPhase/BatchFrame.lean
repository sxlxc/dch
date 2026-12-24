module
public import DCH.Unified.Merger.DisjointCoreTwoPhase.ReverseBatch
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreTwoPhase.Fusion
open PointerMachine HeapFrame DCH.Merger DisjointCore DisjointCoreFront CertRefine
open TieBookWrapper (Heap Row Split)
open FingerTree24Mut (Step)
open DCH.Unified.JoinDelete Cleanup
open scoped Classical

variable {S T : Finset Point} {H : Finset Shortcut}
    {h g : Heap} {v w : Word} {bs : List (SiteBand S T H)}
    {out : Option (EdgeEquality S T H × EdgeEquality S T H × BandJob)}
    {hi : BoundRec} {n : ℕ} {job : Option BandJob}

theorem PendingRows.bounds (a : PendingRows hi h v n g w job) :
    Seed.Contains g h ∧ ∀ j ∈ job, j.addr ∈ h ∧ j.addr ∉ g := by
  induction a with
  | stop _ _ part => exact ⟨fun _ _ lk => (swapSplit part).read lk,by simp⟩
  | pair _ fresh _ _ _ part =>
    refine ⟨fun _ _ lk => (swapSplit part).read (Divide.include_insert fresh _ _ _ lk),?_⟩
    intro j hj
    cases Option.mem_def.mp hj
    exact ⟨by rw [part.eq];simp,fresh⟩
  | cuts part _ _ ih =>
    exact ⟨fun _ _ lk => (swapSplit part).read (ih.1 _ _ lk),fun j m =>
      ⟨by rw [part.eq];exact Finmap.mem_union.mpr (.inr (ih.2 j m).1),(ih.2 j m).2⟩⟩

theorem Streak.bounds (a : Streak h v n g w job) :
    Seed.Contains g h ∧ (∀ j ∈ job, j.addr ∈ h ∧ j.addr ∉ g) ∧ ¬ Barrier h v := by
  cases a with
  | mk fresh _ part more =>
    obtain ⟨inc,live⟩ := more.bounds
    refine ⟨fun _ _ lk => Divide.include_insert fresh _ _ _ ((swapSplit part).read (inc _ _ lk)),
      fun j m => ⟨Finmap.mem_insert.mpr (.inr ?_),(live j m).2⟩,?_⟩
    · rw [part.eq];exact Finmap.mem_union.mpr (.inr (live j m).1)
    simp [Barrier,rightHalf]

theorem ReverseBatch.bounds (a : ReverseBatch h v bs g w out) :
    Seed.Contains g h ∧ (∀ j ∈ jobOf out, j.addr ∈ h ∧ j.addr ∉ g) ∧ ¬ Barrier h v ∧
      0 < bs.length := by
  cases a with
  | cuts part rows =>
    refine ⟨fun _ _ lk => (swapSplit part).read lk,by simp [jobOf],?_,by simp⟩
    simp [Barrier,part.read rows.head,siteRow]
  | orphan part data =>
    refine ⟨fun _ _ lk => (swapSplit part).read lk,by simp [jobOf],?_,by simp⟩
    have lk := part.read (TieBookWrapper.rightRead data.off (Finmap.lookup_insert _))
    simp [Barrier,lk,BandJob.leftHalf]
  | flush rows | join rows =>
    exact ⟨rows.bounds.1,rows.bounds.2.1,rows.bounds.2.2,by simp⟩
  | whole fresh _ =>
    refine ⟨Divide.include_insert fresh _,?_,by simp [Barrier,BandJob.raw],by simp⟩
    simp [jobOf,fresh]

theorem ReverseBatch.insert (a : ReverseBatch h v bs g w out) {i : ℕ} (fresh : i ∉ h)
    (r : TieBookWrapper.Row) :
    ReverseBatch (h.insert i r) v bs (g.insert i r) w out ∧ i ∉ g := by
  have dis : h.Disjoint (single i r) := rows_disjoint_comm
    (rows_disjoint_insert_left (TieBookWrapper.emptySep _) fresh)
  obtain ⟨more,off⟩ := a.frame dis
  rw [rows_union_comm dis,rows_union_comm off,single,← Finmap.insert_union,← Finmap.insert_union,
    Finmap.empty_union,Finmap.empty_union] at more
  exact ⟨more,fun m => off i m (by simp [single])⟩

end DCH.Unified.Merger.DisjointCoreTwoPhase.Fusion
