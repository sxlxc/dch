module

public import DCH.Unified.Merger.MergerReplace.Ledger
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.MergerReplace
open PointerMachine HeapFrame DCH.Merger DCH.Merger.Physical DCH.Unified.JoinDelete
open DCH.JoinDelete.Physical (Directory)
open CertRefine PerturbCmp Filter
open FingerTree24Mut (Step Item)
open Splitter (physSplitter firstPtr lastPtr OpenShape)
open scoped Classical


namespace Ledger
open MergerBands Update
open BridgeCode (PreservesSelections)

private theorem settle (r u a b k n m l z x y : ℕ)
    (room : r ≤ u) (patch : 1+81*l ≤ 81*n) (cover : m ≤ 8*n+z)
    (drop : b+z ≤ a+1+81*l) (bill : k+b ≤ a+r*(n+m))
    (trees : x ≤ y) :
    k+((1+u)*b+x) ≤ (1+u)*a+y+90*u*n := by
  have small := Nat.mul_le_mul_left u (show b+(n+m) ≤ a+90*n by omega)
  have fee := Nat.mul_le_mul_right (n+m) room
  rw [Nat.mul_add,Nat.mul_add u a,← Nat.mul_assoc u 90,Nat.mul_comm u 90] at small
  rw [Nat.add_mul,Nat.add_mul 1 u a,Nat.one_mul,Nat.one_mul]
  omega

/-- The public price of a local renewal once its nonlocal work is
assigned to distinct decreasing occurrence credits. Both source tags
may occur at one coordinate. -/
theorem paid {I : Inputs} {side : Bool} {p : Point} {L : List Point}
    {old new A B : Finset Point} {ticks extra reserve : ℕ}
    (edit : LegalReplace I side p L)
    (keep : PreservesSelections I (I.replace side p L) old new)
    (left : Charges I (I.replace side p L) L old new false A)
    (right : Charges I (I.replace side p L) L old new true B)
    (cover : extra ≤ 8*(1+L.length+(I.report (I.replace side p L)).length)+
      (A.card+B.card))
    (bill : ticks + credit (I.replace side p L) new factor ≤ credit I old factor +
      (rate factor+120) * (1+L.length+(I.report (I.replace side p L)).length+extra)) :
    ticks + potential (I.replace side p L) new reserve ≤ potential I old reserve +
      90*unitPrice*(1+L.length+(I.report (I.replace side p L)).length) := by
  have drop := pay edit keep left right
  exact settle (rate factor+120) unitPrice _ _ _ _ _ L.length _ _ _
    (allowance _).property (by omega) cover (by omega) bill le_rfl

/-- Apply the price bound to the compiled shortcut application, bridge
search and renewal. The charge sets can be chosen after the actual
search returns its list of departures. -/
theorem renew_runs {I : Inputs} {side : Bool} {p : Point} {L : List Point}
    {old new : Finset Point} {e : Update.Edit} {q : Query} {pool : Finset Point}
    {w : Renew.Window} {s : Store SymbolicApply.ApplyRegs 10}
    {b : Fin SymbolicBridgeSearch.SearchRegs → Word} {points marks c : Fin 16 → Word}
    {d : Fin SymbolicCreate.CreateRegs → Word} {base : Rows 10}
    (legal : I.Legal) (edit : LegalReplace I side p L)
    (keep : PreservesSelections I (I.replace side p L) old new)
    (ready : e.Ready pool s) (query : q.Ready pool ⟨b,e.heap s.heap⟩)
    (tapes : Renew.Local points marks c d (e.heap s.heap) w base)
    (patch : e.patch.length ≤ L.length+2) :
    ∃ (v : Store R 10) (r : SearchResult) (vtx mrk u : Mem) (t : Renew.Machine) (l k : Rows 10),
      renew.Runs (file s.reg b points marks c d s.heap)
        (Banks.store v.reg (Renew.args vtx.reg mrk.reg u.reg t.reg t.heap).reg t.heap)
        (cost e r w) (s.size+4*w.size) ∧ Found e q s.heap v r ∧ Renew.Installed t w base l k ∧
      ∀ {A B : Finset Point} (reserve : ℕ),
        Charges I (I.replace side p L) L old new false A →
        Charges I (I.replace side p L) L old new true B →
        w.size + r.departures.length ≤
          8*(1+L.length+(I.report (I.replace side p L)).length)+(A.card+B.card) →
        cost e r w + potential (I.replace side p L) new reserve ≤ potential I old reserve +
          90*unitPrice*(1+L.length+(I.report (I.replace side p L)).length) := by
  obtain ⟨v,r,vtx,mrk,u,t,l,k,go,found,installed⟩ := Update.renew_runs ready query tapes
  refine ⟨v,r,vtx,mrk,u,t,l,k,go,found,installed,?_⟩
  intro A B reserve left right cover
  apply Ledger.paid edit keep left right cover
  have h := Update.paid factor w legal edit found patch keep
  dsimp only at h
  rw [← Nat.add_assoc (1+L.length+_) w.size,Nat.add_mul]
  exact le_trans (Nat.add_le_add_right (show cost e r w ≤ bill e r w _ from
    Nat.le_trans (Nat.le_succ _) (Nat.le_add_right _ _)) _) (h.trans (by omega))

end Ledger

end DCH.Unified.Merger.MergerReplace
