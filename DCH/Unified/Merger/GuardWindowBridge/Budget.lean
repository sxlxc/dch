module

public import DCH.Unified.Merger.GuardWindowBridge.Family
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.GuardWindowBridge
open PointerMachine HeapFrame DCH.Merger DCH.Merger.Physical DCH.Unified.JoinDelete
open DCH.JoinDelete.Physical (Directory)
open MergerReplace CertRefine PerturbCmp Filter PhysMergerImpl MergerBands GuardWindow
open FingerTree24Mut (Step)
open scoped Classical

namespace Billing
open BridgeCode MergerCharges BypassTable Queue
variable {qs : List Ticket} {rs : List SearchResult} {I : Inputs} {side : Bool}
    {v : SpliceView} {L : List Point} {damage : Damage}
local notation "J" => I.replace side v.old L

theorem moves {base h pool} (a : Family I side v L damage qs) (legal : I.Legal)
    (edit : LegalReplace I side v.old L)
    (gp : GeneralPosition I.points) (gp' : GeneralPosition (J).points)
    (dis : exclusive I) (dis' : exclusive J)
    (ts : Tape h base pool qs) (hits : List.Forall₂ Sound qs rs) (old new : Finset Point) :
    (departures qs rs).length ≤ 14*(L.length + 16 +
      (drops I J L old new false ∪ drops I J L old new true).card) := by
  let E := (qs.map a.edge).toFinset
  let D := drops I J L old new false ∪ drops I J L old new true
  let Q := (L.toFinset ∪ a.packet.corners v) ∪ D
  have sep (g) : GeometricallySeparated (savedPairs (a.table g)) := by
    rw [a.keys]
    exact a.packet.separated a.view (List.mem_toFinset.mpr edit.present) side g
  have covered (e) (he : e ∈ E) : (a.run e).departed.toFinset ⊆ Q := by
    have m := List.mem_toFinset.mp he
    have edge := a.adjacent e m
    have target := a.target e m
    rw [← a.finish e m] at edge target
    obtain ⟨rev,_,_,origin,ev,left,right⟩ := a.origin e m
    intro x hx
    by_cases fresh : x ∈ L
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (List.mem_toFinset.mpr fresh))
    have fall := origin.general_departures legal edit a.view a.gone a.cut gp gp' dis dis'
      a.packet a.table a.keys sep rev old new factor ev edge target left right (List.mem_toFinset.mp hx)
    rcases fall.resolve_left fresh with corner | ⟨g,credit⟩
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ corner)
    apply Finset.mem_union_right
    cases g
    · exact Finset.mem_union_left _ (mem_drops.mpr ⟨fresh,credit⟩)
    exact Finset.mem_union_right _ (mem_drops.mpr ⟨fresh,credit⟩)
  have certified := executedRuns_valid (E:=E) a.run
    (fun e m => a.adjacent e (List.mem_toFinset.mp m))
    (fun e m => a.finish e (List.mem_toFinset.mp m))
    (fun e m => a.used e (List.mem_toFinset.mp m))
  have cnt (e) (m : e ∈ E) : (a.run e).departed.length = ∑ x ∈ Q,(a.run e).departed.count x := by
    rw [← List.sum_toFinset_count_eq_length]
    apply Finset.sum_subset (covered e m)
    intro x _ no
    simpa using (List.count_eq_zero.mpr (fun k => no (List.mem_toFinset.mpr k)))
  have card : Q.card ≤ L.length+16+D.card := (Finset.card_union_le ..).trans
    (Nat.add_le_add_right ((Finset.card_union_le ..).trans
      (Nat.add_le_add (List.toFinset_card_le _) (a.packet.corner_count v))) _)
  rw [lengths ts hits a.distinct a.matchQ,Finset.sum_congr rfl cnt,Finset.sum_comm]
  calc
    _ ≤ ∑ _x ∈ Q,14 := Finset.sum_le_sum (fun x _ =>
      ((bridgeMoveMultiplicity certified x).2).trans (by have := damage.small.2;omega))
    _ ≤ _ := by simp only [Finset.sum_const,smul_eq_mul];unfold D at card;omega

end Billing

end DCH.Unified.Merger.GuardWindowBridge
