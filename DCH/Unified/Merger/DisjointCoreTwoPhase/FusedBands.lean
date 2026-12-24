module
public import DCH.Unified.Merger.DisjointCoreTwoPhase.PackBands
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreTwoPhase.Fusion
open PointerMachine HeapFrame DCH.Merger DisjointCore DisjointCoreFront CertRefine
open TieBookWrapper (Heap Split)
open DCH.Unified.JoinDelete ArchiveWindow
open FingerTree24Mut (Step)
open scoped Classical

variable {S T : Finset Point} {H D : Finset Shortcut}
    {tab : CandidateTable T} {blocks : List (HeldSegment S D tab)}
    {x : Data} {side : Bool} {τ : PerturbCmp.Params} {f g h : Heap}
    {rel : SiteBand S T H → SiteData → Prop} {bs : List (SiteBand S T H)}
    {zs ys : List SiteData} {n : ℕ} {w : Word} {s : State}

theorem BandTape.mono (tape : BandTape f x side τ h w blocks)
    (inc : Seed.Contains f g) : BandTape g x side τ h w blocks := by
  induction tape with
  | nil => exact .nil
  | cons _ data off ih => exact .cons ih (data.mono inc) off

theorem Pushed.contains (out : Pushed side g w h ys) : Seed.Contains g h := by
  induction out with
  | nil => exact fun _ _ lk => lk
  | cons sep off _ _ _ _ _ _ ih =>
    exact fun _ _ lk => ih _ _ (Divide.include_insert off _ _ _ (TieBookWrapper.rightRead sep lk))

theorem packAll_bands
    (stack : BandStack (fun j b => j.Valid f x side τ b) f rel s.heap (saved s (arg 3)) bs zs blocks n)
    (zero : saved s (arg 9) = .nil) (start : saved s (cell 31) = .nil) :
    ∃ t g u, packAllRoutine.Runs s t (380*bs.length+3) s.size ∧ t.size + n = s.size ∧
      Split t.heap u g ∧ BandTape g x side τ u (saved t (cell 25)) blocks.reverse ∧
      Retained f .nil g (saved t (cell 31)) zs.reverse := by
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
  obtain ⟨t,g,d,go,sz,split,rows,out,_,_⟩ := stack.loop_runs part (keep _ (by decide))
    ((keep _ (by decide)).trans zero) tape acc
  rw [List.append_nil] at out rows
  exact ⟨t,g,d,(Routine.seq_runs (port 27) one go).mono (by omega) (max_le le_rfl le_rfl),
    sz,split,rows.mono out.rows.1,out⟩

/-- The two output lists have independent heads. The retained chain is in
forward order. The candidate worklist is in archive stack order. -/
theorem packAndFuse_bands
    (stack : BandStack (fun j b => j.Valid f x side τ b) f rel s.heap (saved s (arg 3)) bs zs blocks n)
    (zero : saved s (arg 9) = .nil) (start : saved s (cell 31) = .nil) :
    ∃ t g ys k, (packAndFuse side).Runs s t k (s.size + capacity ys) ∧
      Hardware.Audited (packAndFuse side) s t k (s.size + capacity ys) ∧
      Retained f .nil g (saved t (cell 31)) zs.reverse ∧ Pushed side g .nil t.heap ys ∧
      (∀ z ∈ zs.reverse, Clean t.heap z) ∧
      ((interiorBands bs.reverse).filter isForward).Forall₂ rel zs.reverse ∧
      blocks.reverse.map Seeding.columns = (interiorBands bs.reverse).filterMap reverseColumns ∧
      blocks.Forall₂ (CandidateModels side τ) ys.reverse ∧
      t.reg (port 1) = front (ys.reverse.map SiteData.addr) ∧ saved t (arg 9) = .nil ∧
      k + archiveReserve ys ≤ 380*bs.length + buildCost ys + 13 := by
  obtain ⟨u,g,d,one,sz,split,tape,ret⟩ := packAll_bands stack zero start
  obtain ⟨t,ys,k,two,_,out,models,work,nil,bank,pay⟩ := fuseAll_bands tape split
  have go := (Routine.seq_runs (port 27) one two).mono le_rfl
    (show _ ≤ s.size + capacity ys by omega)
  have ready := ret.rows
  have link := bank (cell 31) (by unfold Protected;decide)
  refine ⟨t,g,ys,_,go,Hardware.audited go,by rw [link];exact ret,out,
    fun z m => (ready.2.2 z m).mono out.contains,stack.models.1,stack.models.2,?_,work,nil,by omega⟩
  simpa using List.forall₂_reverse_iff.mpr models

end DCH.Unified.Merger.DisjointCoreTwoPhase.Fusion
