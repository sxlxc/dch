module
public import DCH.Unified.Merger.DisjointCoreWindow.OpeningScan
public import DCH.Unified.Merger.DisjointCoreWindow.GuardedEdit
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreWindow
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront PerturbCmp
open TieBookWrapper (Heap Row Split Name volume)
open scoped Classical
open FingerTree24Mut (Step)
open PacketSite
open Cursor (At keys)
open SplitterFast (fastSplitter K_step)
open FingerTree24SplitJoin (Rep)

open SideQueue CutList RetireQueue Opening

def openWindowRoutine : Routine R_win 10 :=
  .seq (win 8) (rConst 0 (win 7)) (ifEq (Handoff.cell 4) (win 7) (loop false) (loop true))

variable {s t v y : Mem} {x data : Data} {f h g : Heap} {zs : List SiteData}
  {r : ℕ} {b flip : Bool} {I J : Inputs} {K G : Finset Point} {p : Point} {xs : List Point}
  {u u' : Name} {a : Anchors} {lo hi : Loc}

theorem Opening.liftRows (sp : Split h g f) (rd : WindowQueue.Rows g zs) : WindowQueue.Rows h zs := by
  induction zs with
  | nil => trivial
  | cons z zs ih =>
    obtain ⟨⟨p,q,site,l,r⟩,more⟩ := rd
    exact ⟨⟨p,q,sp.read site,sp.read l,sp.read r⟩,ih more⟩

def Opening.queueBit (s : Mem) := if s.reg (Handoff.cell 4) = .scalar 0 then false else true

theorem GuardedEdit.queue (out : GuardedEdit r I J K G b flip p xs u u' f x data a lo hi zs v y s) :
    Queue s.heap (queueBit s) (side zs (!b)) ∧ s.reg (Handoff.cell 9) = .nil := by
  obtain ⟨_,_,_,_,part,_,_,_,act,rows,live,_⟩ := out.station.frame
  obtain ⟨d,_,_,eq,wait,_⟩ := out.splice
  refine ⟨⟨liftRows part rows,eq ▸ wait.distinct,?_⟩,act.ready.zero⟩
  intro z m
  have flags := (act.allFlags z (by rw [side_twice,ite_eq_left rfl];exact m)).2
  obtain ⟨_,l,h⟩ := SideQueue.uniform m
  have cl := live _ m
  refine ⟨?_,cl.closed,⟨l,h⟩,fun _ _ lk => part.read (cl.stored _ _ lk),cl.tree⟩
  cases pol : z.polarity <;> simp [queueBit,flags,SiteData.flags,l,h,pol]

/-- Process the stationary queue in its physical order. The cursor table is
read from the input register bank, one four-word entry for each site. -/
theorem openWindowRoutine_runs
    (out : GuardedEdit r I J K G b flip p xs u u' f x data a lo hi zs v y s) :
    ∃ t ys m gone, openWindowRoutine.Runs s t 2673 s.size ∧ Preserved s t ∧
      Batch t.heap (ends s) 32 (side zs (!b)) ys m gone ∧ Effect s.heap t.heap (side zs (!b)) gone := by
  let q := s.put (win 7) (.scalar 0)
  have high : High s q := fun i hi => Function.update_of_ne
    (show i ≠ win 7 from fun e => by subst i;exact (by decide : ¬37 ≤ (win 7).val) hi) _ _
  obtain ⟨input,zero⟩ := out.queue
  obtain ⟨t,ys,m,gone,run,save,batch,log⟩ := loop_runs (s:=q) input out.station.small
    ((high _ (le_trans (by decide) (cell_high _))).trans zero) out.station.current
  have e : q.reg (Handoff.cell 4) = s.reg (Handoff.cell 4) := high _ (le_trans (by decide) (cell_high _))
  have branch : (ifEq (Handoff.cell 4) (win 7) (loop false) (loop true)).Runs q t
      (2670+1) (max q.size q.size) := by
    unfold queueBit at run
    split at run
    · exact ifEq_true (e.trans (by assumption : s.reg (Handoff.cell 4) = .scalar 0)) run
    exact ifEq_false (fun h => by apply ‹s.reg (Handoff.cell 4) ≠ .scalar 0›;exact e.symm.trans h) run
  rw [high.ends_eq] at batch
  exact ⟨t,ys,m,gone,(Routine.seq_runs (win 8) (rConst_runs s 0 (win 7)) branch).mono
    le_rfl (max_le le_rfl (max_le le_rfl le_rfl)),⟨save.head,save.left,save.right,
    fun i => (save.saved i).trans (high _ (le_trans (by decide) (cell_high i)))⟩,batch,log⟩

end DCH.Unified.Merger.DisjointCoreWindow
