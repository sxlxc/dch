module

public import DCH.Unified.Merger.PhysMergerImpl.Search
public import DCH.Unified.Merger.MergerBands.Project
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerImpl
open PointerMachine HeapFrame DCH.Merger DCH.Merger.Physical DCH.Unified.JoinDelete
open DCH.JoinDelete.Physical (Directory)
open CertRefine PerturbCmp Filter
open FingerTree24Mut (Step)
open scoped Classical

namespace Repair
open MergerBands SymbolicBridgeSearch PointerBridgeSearch
open MergerBands.Update (Edit Query Applied Contact)
open SymbolicApply (ApplyRegs applyLinearConst applyShortcutsRoutine applyShortcutsRoutine_sound)
open SymbolicCreate (CreateRegs)

abbrev BanksCount := R + Renew.Regs

def renew : Routine BanksCount 10 := Banks.join search Renew.localRoutine (Fin.castAdd _ 8)

def file (a : Fin ApplyRegs → Word) (b : Fin PtrRegs → Word)
    (points marks c : Fin 16 → Word) (d : Fin CreateRegs → Word) (h : Rows 10) : Store BanksCount 10 :=
  Banks.store (Banks.store a b h).reg (Renew.args points marks c d h).reg h

def cost (e : Edit) (r : SearchResult) (w : Renew.Window) :=
  work e r + 1 + (w.size+1)*Renew.localRate

theorem renew_runs {e : Edit} {q : Query} {pool : Finset Point} {w : Renew.Window}
    {s : Store ApplyRegs 10} {b : Fin PtrRegs → Word}
    {points marks c : Fin 16 → Word} {d : Fin CreateRegs → Word} {base : Rows 10}
    (edit : e.Ready pool s) (query : Ready q pool ⟨b,e.heap s.heap⟩)
    (tapes : Renew.Local points marks c d (e.heap s.heap) w base) :
    ∃ (v : Store R 10) (r : SearchResult) (vtx mrk u : Mem) (t : Renew.Machine) (l k : Rows 10),
      renew.Runs (file s.reg b points marks c d s.heap)
        (Banks.store v.reg (Renew.args vtx.reg mrk.reg u.reg t.reg t.heap).reg t.heap)
        (cost e r w) (s.size+4*w.size) ∧ Found e q s.heap v r ∧ Renew.Installed t w base l k := by
  obtain ⟨v,r,run,found⟩ := search_runs edit query
  rw [← found.heap] at tapes
  obtain ⟨vtx,mrk,u,t,l,k,go,installed⟩ := Renew.localRoutine_runs tapes
  have le : v.size ≤ s.size := run.output_size
  have all := Banks.runs (b:=(Renew.args points marks c d s.heap).reg) (Fin.castAdd (16+(16+CreateRegs)) (8 : Fin 16)) run go
  change (renew.Runs _ _ _ (max s.size (v.size+4*w.size))) at all
  exact ⟨v,r,vtx,mrk,u,t,l,k,all.mono le_rfl (by omega),found,installed⟩

def bill (e : Edit) (r : SearchResult) (w : Renew.Window) (n : ℕ) :=
  cost e r w + 1 + (38*n+12)

def rate (c : ℕ) := SymbolicApply.applyLinearConst * 3 +
  ptrSearchStepClock + ptrSearchInitClock +
  Renew.localRate + 2*(c+3) + 60

theorem paid {I : Inputs} {p : Point} {side : Bool} {L : List Point}
    {e : Edit} {q : Query} {s : Store R 10} {r : SearchResult} {h : Rows 10}
    {old new : Finset Point} (c : ℕ) (w : Renew.Window) (legal : I.Legal)
    (edit : LegalReplace I side p L) (found : Found e q h s r)
    (patch : e.patch.length ≤ L.length+2)
    (keep : BridgeCode.PreservesSelections I (I.replace side p L) old new) :
    let J := I.replace side p L
    let n := (I.report J).length
    bill e r w n + credit J new c ≤ credit I old c +
      rate c * (1 + L.length + n + w.size + r.departures.length) := by
  have balance := replace_credit c legal edit keep
  dsimp only at balance ⊢
  rw [PerturbBridge.hull_report legal edit] at balance
  let N := 1 + L.length + (I.report (I.replace side p L)).length + w.size + r.departures.length
  have a := Nat.mul_le_mul_left SymbolicApply.applyLinearConst
    (show e.patch.length+1 ≤ 3*N by unfold N;omega)
  have b := Nat.mul_le_mul_left ptrSearchStepClock
    (show r.tests ≤ N by unfold N;have := found.tests;omega)
  have g := Nat.mul_le_mul_left ptrSearchInitClock
    (show 1 ≤ N by unfold N;omega)
  have f := Nat.mul_le_mul_right Renew.localRate (show w.size+1 ≤ N by unfold N;omega)
  have i := Nat.mul_le_mul_left (2*(c+3)) (show L.length ≤ N by unfold N;omega)
  rw [Nat.mul_one] at g
  rw [Nat.mul_comm N] at f
  rw [← Nat.mul_assoc] at a
  unfold bill cost work rate
  simp only [Nat.add_mul,Nat.one_mul] at balance f ⊢
  unfold N at a b g f i
  omega


end Repair

end DCH.Unified.Merger.PhysMergerImpl
