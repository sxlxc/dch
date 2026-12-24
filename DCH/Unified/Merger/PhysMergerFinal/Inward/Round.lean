module
public import DCH.Unified.Merger.TwoPhaseEngine.ContactRound
import Mathlib.Tactic

/-! Track the saved worklist and endpoint registers through one contact comparison. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Start.Inward
open PointerMachine HeapFrame DCH.Merger DisjointCore DisjointCoreFront DisjointCoreTwoPhase
open ColumnRay SymbolicApply FingerTree24Mut PerturbCmp Overlay
open TieBookWrapper (Heap)
open TwoPhaseEngine TwoPhaseEngine.Contact
open DCH.Unified.JoinDelete (ifEq ifEq_true ifEq_false)
open scoped Classical

variable {s t u : State} {f : Heap} {q p r : Exact.Query}
  {east pick more : Bool} {τ : Params}

/-- Only the four active edge caches may move in the high bank. -/
def Keeps (s t : State) :=
  ∀ i : Fin 32, i.val < 6 ∨ 9 < i.val → bankRegs t i = bankRegs s i

theorem Keeps.trans (a : Keeps s t) (b : Keeps t u) : Keeps s u :=
  fun i h => (b i h).trans (a i h)

theorem keeps_of_bank (eq : bankRegs t = bankRegs s) : Keeps s t :=
  fun i _ => congrFun eq i

theorem advance_keeps {v : Loc} (cur : At s q) (sub : CertRefine.Seed.Contains f s.heap)
    (edge : Link pick f east (if pick then q.b else q.d) v) :
    ∃ t, (advance east pick).Runs s t 10 s.size ∧ t.heap = s.heap ∧
      t.reg (port 14) = s.reg (port 14) ∧ At t (next q pick v) ∧ Keeps s t := by
  obtain ⟨⟨x,y,z,w⟩,nil⟩ := cur
  cases pick
  · obtain ⟨t,go,hp,bit,r,l,keep⟩ := move_runs 9 8 (by decide) w edge sub
    exact ⟨t,go,hp,bit,⟨⟨(keep _ (by decide) (by decide)).trans x,
      (keep _ (by decide) (by decide)).trans y,l,r⟩,(keep _ (by decide) (by decide)).trans nil⟩,
      fun i h => keep i (by omega) (by omega)⟩
  obtain ⟨t,go,hp,bit,r,l,keep⟩ := move_runs 7 6 (by decide) y edge sub
  exact ⟨t,go,hp,bit,⟨⟨l,r,(keep _ (by decide) (by decide)).trans z,
    (keep _ (by decide) (by decide)).trans w⟩,(keep _ (by decide) (by decide)).trans nil⟩,
    fun i h => keep i (by omega) (by omega)⟩

theorem shift_keeps (cur : At s q) (ready : q.ready f) (sub : CertRefine.Seed.Contains f s.heap)
    (visit : Contact.Visit f east q r more) :
    let p := bit east q none
    ∃ t, (shift east p).Runs s t (fee east (some p)+12) s.size ∧
      t.heap = s.heap ∧ At t r ∧ Signal t more ∧ Keeps s t := by
  intro p
  obtain ⟨u,go,hp,bank,res⟩ := test_runs east (some p) cur ready sub
  have cu := cur.keep bank
  cases visit with
  | stop hit =>
    have eq := res.mpr hit
    have run := ifEq_true (Q:=advance east p) eq (Routine.skip_runs u)
    exact ⟨u,(Routine.seq_runs (port 27) go run).mono (by omega)
      (max_le le_rfl (max_le go.output_size go.output_size)),hp,cu,iff_of_true eq rfl,
      keeps_of_bank bank⟩
  | step pick choice above hop =>
    subst pick
    have ne := mt res.mp (Bool.not_eq_false _ |>.mpr above)
    obtain ⟨t,call,same,bit_,out,keep⟩ := advance_keeps cu (by rw [hp];exact sub) hop
    have run := ifEq_false (P:=.skip _ _) ne call
    refine ⟨t,(Routine.seq_runs (port 27) go run).mono (by omega)
      (max_le le_rfl (max_le go.output_size go.output_size)),same.trans hp,out,?_,
      (keeps_of_bank bank).trans keep⟩
    have zero : t.reg (high 15) = u.reg (high 15) := out.2.trans cu.2.symm
    simp [Signal,bit_,zero,ne]

theorem round_keeps (cur : At s q) (ready : q.ready f) (sub : CertRefine.Seed.Contains f s.heap)
    (visit : Contact.Visit f east q r more) :
    ∃ t, (Contact.round east).Runs s t (Contact.rate east) s.size ∧
      t.heap = s.heap ∧ At t r ∧ Signal t more ∧ Keeps s t := by
  obtain ⟨u,go,hp,bank,res⟩ := test_runs east none cur ready sub
  obtain ⟨t,call,same,out,sg,keep⟩ := shift_keeps (cur.keep bank) ready (by rw [hp];exact sub) visit
  refine ⟨t,?_,same.trans hp,out,sg,(keeps_of_bank bank).trans keep⟩
  cases e : bit east q none
  · rw [e] at call
    have run := ifEq_true (Q:=shift east true) (res.mpr e) call
    exact (Routine.seq_runs (port 27) go run).mono (by unfold Contact.rate;omega)
      (max_le le_rfl (max_le go.output_size go.output_size))
  rw [e] at call
  have run := ifEq_false (P:=shift east false) (mt res.mp (by simp [e])) call
  exact (Routine.seq_runs (port 27) go run).mono (by unfold Contact.rate;omega)
    (max_le le_rfl (max_le go.output_size go.output_size))

end DCH.Unified.Merger.PhysMergerFinal.Start.Inward
