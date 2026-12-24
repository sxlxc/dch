module
public import DCH.Unified.Merger.DisjointCoreTwoPhase.CoalescingLoop
public import DCH.Unified.Merger.DisjointCoreTwoPhase.BandWorklist
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreTwoPhase.Fusion
open PointerMachine HeapFrame DCH.Merger DisjointCore DisjointCoreFront CertRefine
open TieBookWrapper (Heap Row Split)
open FingerTree24Mut (Step)
open DCH.Unified.JoinDelete Cleanup
open scoped Classical

open ArchiveWindow
variable {S T : Finset Point} {H D : Finset Shortcut}
    {tab : CandidateTable T} {blocks : List (HeldSegment S D tab)}
    {x : Data} {side : Bool} {τ : PerturbCmp.Params} {f g h : Heap}
    {rel : SiteBand S T H → SiteData → Prop} {bs : List (SiteBand S T H)}
    {zs ys : List SiteData} {w : Word} {s : State}

theorem Pushed.domain (out : Pushed side g w h ys) (i : ℕ) :
    i ∈ h ↔ i ∈ g ∨ i ∈ owned ys := by
  induction out with
  | nil => simp [owned]
  | cons _ _ _ _ _ _ _ _ ih =>
    rw [ih]
    simp only [Finmap.mem_insert,Finmap.mem_union,owned,List.flatMap_cons,
      List.mem_append,List.mem_cons,Finset.mem_toList,Finmap.mem_keys]
    tauto

theorem packAll_coalescing
    (stack : CoalescingStack (fun j b => j.Valid f x side τ b) f rel s.heap (saved s (arg 3)) bs zs blocks)
    (zero : saved s (arg 9) = .nil) (start : saved s (cell 31) = .nil) :
    ∃ t g u, packAllRoutine.Runs s t (386*bs.length+3) s.size ∧
      Hardware.Audited packAllRoutine s t (386*bs.length+3) s.size ∧
      Split t.heap u g ∧ BandTape g x side τ u (saved t (cell 25)) blocks.reverse ∧
      Retained f .nil g (saved t (cell 31)) zs.reverse ∧
      saved t (arg 3) = .nil ∧ PackPreserved s t := by
  let u := s.put (slot (cell 25)) .nil
  have one : ((Step.clear (slot (cell 25)) : Step R_tp 10).toRoutine (port 27)).Runs s u 1 s.size :=
    (Step.sound _ _ rfl).1
  have keep (k : Fin R_core) (d : k.val ≠ (cell 25).val) : saved u k = saved s k :=
    Function.update_of_ne (slots_ne d) ..
  have acc : Retained f .nil f (saved u (cell 31)) [] := by
    rw [keep _ (by decide),start];exact .nil
  have part : Split u.heap s.heap ∅ := ⟨Finmap.union_empty.symm,rows_disjoint_comm (TieBookWrapper.emptySep _)⟩
  have tape : BandTape (tab:=tab) (S:=S) (D:=D) f x side τ ∅ (saved u (cell 25)) [] := by
    rw [reg_saved];simp [u,Store.put];exact .nil
  obtain ⟨t,g,d,go,split,rows,out,stop,save⟩ := stack.loop_runs part (keep _ (by decide))
    ((keep _ (by decide)).trans zero) tape acc
  rw [List.append_nil] at out rows
  have run : packAllRoutine.Runs s t (386*bs.length+3) s.size :=
    (Routine.seq_runs (port 27) one go).mono (by omega) (max_le le_rfl le_rfl)
  refine ⟨t,g,d,run,Hardware.audited run,split,rows.mono out.rows.1,out,stop,?_⟩
  intro i hi a b
  exact (save i (fun e => (by decide : ¬10 ≤ (arg 3).val) (e ▸ hi)) b a
    (fun e => (by decide : ¬10 ≤ pendingEq.val) (e ▸ hi))).trans (keep i (fun e => a (Fin.ext e)))

/-- Both output lists correspond to the filtered fusion of the raw bands.
All surviving rows outside the base heap are enumerated by the retained
headers and the new candidate forests. -/
theorem packAndFuse_coalescing
    (stack : CoalescingStack (fun j b => j.Valid f x side τ b) f rel s.heap (saved s (arg 3)) bs zs blocks)
    (zero : saved s (arg 9) = .nil) (start : saved s (cell 31) = .nil) :
    ∃ t g ys k, (packAndFuse side).Runs s t k (s.size + capacity ys) ∧
      Hardware.Audited (packAndFuse side) s t k (s.size + capacity ys) ∧
      Retained f .nil g (saved t (cell 31)) zs.reverse ∧ Pushed side g .nil t.heap ys ∧
      (∀ i, i ∈ t.heap ↔ i ∈ f ∨ i ∈ zs.map SiteData.addr ∨ i ∈ owned ys) ∧
      (∀ z ∈ zs.reverse, Clean t.heap z) ∧
      ((interiorBands bs.reverse).filter isForward).Forall₂ rel zs.reverse ∧
      blocks.reverse.map Seeding.columns = (interiorBands bs.reverse).filterMap reverseColumns ∧
      blocks.Forall₂ (CandidateModels side τ) ys.reverse ∧
      t.reg (port 1) = front (ys.reverse.map SiteData.addr) ∧ saved t (arg 9) = .nil ∧
      (∀ i, Protected i → i ≠ cell 25 → i ≠ cell 31 → saved t i = saved s i) ∧
      k + archiveReserve ys ≤ 386*bs.length + buildCost ys + 13 := by
  obtain ⟨u,g,d,one,_,split,tape,ret,_,save⟩ := packAll_coalescing stack zero start
  obtain ⟨t,ys,k,two,_,out,models,work,nil,bank,pay⟩ := fuseAll_bands tape split
  have go := (Routine.seq_runs (port 27) one two).mono le_rfl
    (show _ ≤ s.size + capacity ys by have := one.output_size;omega)
  have ready := ret.rows
  have link := bank (cell 31) (by unfold Protected;decide)
  refine ⟨t,g,ys,_,go,Hardware.audited go,by rw [link];exact ret,out,?_,
    fun z m => (ready.2.2 z m).mono out.contains,stack.models.1,stack.models.2,?_,work,nil,
    fun i hi a b => (bank i hi).trans (save i hi.1 a b),by omega⟩
  · intro i
    rw [out.domain,(ret.lookup i).1,List.map_reverse,List.mem_reverse,or_assoc]
    tauto
  simpa using List.forall₂_reverse_iff.mpr models

end DCH.Unified.Merger.DisjointCoreTwoPhase.Fusion
