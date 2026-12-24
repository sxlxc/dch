module
public import DCH.Unified.Merger.PhysMergerFinal.Inward.Round
import Mathlib.Tactic

/-! Guard the two-finger comparison by the far endpoints of a site. A nil
first cache distinguishes exhaustion from a detected contact. -/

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

structure Gate where
  first : Word
  second : Word
  flag : Word

def gate (s : State) : Gate := ⟨bankRegs s 10,bankRegs s 11,bankRegs s 14⟩

def Gate.stops (g : Gate) (q : Exact.Query) :=
  g.flag = .nil ∧ g.first = .ptr q.b.cache ∧ g.second = .ptr q.d.cache

theorem Keeps.gate_eq (a : Keeps s t) : gate t = gate s := by
  rw [gate,gate,a 10 (by decide),a 11 (by decide),a 14 (by decide)]

def exhausted : Machine :=
  (Step.seq (.clear (high 6)) (.clear (port 14))).toRoutine (port 27)

def guard (east : Bool) : Machine :=
  let go := Contact.round east
  ifEq (high 14) (high 15)
    (ifEq (high 10) (high 7) (ifEq (high 11) (high 9) exhausted go) go) go

def rate (east : Bool) := Contact.rate east + 3

variable {g : Gate}

private theorem tests (cur : At s q) (eq : gate s = g) :
    g.stops q ↔ s.reg (high 14) = s.reg (high 15) ∧
      s.reg (high 10) = s.reg (high 7) ∧ s.reg (high 11) = s.reg (high 9) := by
  obtain ⟨⟨_,b,_,d⟩,nil⟩ := cur
  subst g
  change _ ↔ bankRegs s 14 = bankRegs s 15 ∧ bankRegs s 10 = bankRegs s 7 ∧
    bankRegs s 11 = bankRegs s 9
  rw [b,d,nil]
  rfl

theorem contact_runs (cur : At s q) (eq : gate s = g) (safe : ¬ g.stops q)
    (ready : q.ready f) (sub : CertRefine.Seed.Contains f s.heap)
    (visit : Contact.Visit f east q r more) :
    ∃ t, (guard east).Runs s t (rate east) s.size ∧
      t.heap = s.heap ∧ At t r ∧ Signal t more ∧ Keeps s t := by
  obtain ⟨t,go,hp,at_,signal,keep⟩ := round_keeps cur ready sub visit
  refine ⟨_,?_,hp,at_,signal,keep⟩
  let run := Contact.round east
  let last := ifEq (high 11) (high 9) exhausted run
  by_cases tag : s.reg (high 14) = s.reg (high 15)
  · by_cases one : s.reg (high 10) = s.reg (high 7)
    · have two : s.reg (high 11) ≠ s.reg (high 9) :=
        fun h => safe ((tests cur eq).mpr ⟨tag,one,h⟩)
      exact (ifEq_true (Q:=run) tag (ifEq_true (Q:=run) one
        (ifEq_false (P:=exhausted) two go))).mono le_rfl (by simp)
    exact (ifEq_true (Q:=run) tag (ifEq_false (P:=last) one go)).mono
      (by unfold rate; omega) (by simp)
  exact (ifEq_false (P:=ifEq (high 10) (high 7) last run) tag go).mono
    (by unfold rate; omega) (by simp)

theorem exhausted_runs (east : Bool) (cur : At s q) (eq : gate s = g) (hit : g.stops q) :
    ∃ t, (guard east).Runs s t (rate east) s.size ∧ t.heap = s.heap ∧
      bankRegs t 6 = .nil ∧ Signal t false ∧ Keeps s t := by
  obtain ⟨tag,one,two⟩ := (tests cur eq).mp hit
  let t := (s.put (high 6) .nil).put (port 14) .nil
  have step : exhausted.Runs s t 3 s.size := (Step.sound _ _ rfl).1
  have go := ifEq_true (Q:=Contact.round east) tag (ifEq_true (Q:=Contact.round east) one
    (ifEq_true (Q:=Contact.round east) two step))
  have keep : Keeps s t := by
    intro i hi
    have ne : high i ≠ high 6 := Exact.high_ne (by omega)
    change t.reg (high i) = s.reg (high i)
    simp [t,Store.put,ne,show high i ≠ port 14 from apart _ _]
  refine ⟨t,go.mono (by unfold rate Contact.rate; omega) (by simp),rfl,?_,?_,keep⟩
  · exact by simp [bankRegs,Fusion.reg_saved,t,Store.put,high,apart]
  have nil : t.reg (high 15) = .nil := (keep 15 (by decide)).trans cur.2
  exact iff_of_true (by rw [nil]; rfl) rfl

end DCH.Unified.Merger.PhysMergerFinal.Start.Inward
