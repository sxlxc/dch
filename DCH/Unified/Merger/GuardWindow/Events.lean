module

public import DCH.Unified.Merger.GuardWindow.Run
public import DCH.Merger.PublicEqualityDamage
public import DCH.Unified.Merger.MergerCharges
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.GuardWindow
open PointerMachine HeapFrame DCH.Merger DCH.Merger.Physical DCH.Unified.JoinDelete
open DCH.JoinDelete.Physical (Directory)
open MergerReplace CertRefine PerturbCmp Filter PhysMergerImpl MergerBands
open FingerTree24Mut (Step)
open scoped Classical

namespace Queue

variable {I : Inputs} {side : Bool} {p : Point} {L : List Point}
    {qs : List Ticket} {rs : List SearchResult}
local notation "J" => I.replace side p L

/-- The ticket key is the separating column of the crossing. -/
structure Events (I K : Inputs) (qs : List Ticket) (crossing : Ticket → Point)
    (moved : Finset Point) : Prop where
  exactSet : ((qs.map crossing).toFinset : Set Point) =
    (K.equalities \ I.equalities) ∪ (moved : Set Point)
  distinct : (qs.map crossing).Nodup
  damaged : moved.card ≤ 6
  current : (moved : Set Point) ⊆ K.equalities

theorem Events.count {crossing : Ticket → Point} {moved : Finset Point}
    (ev : Events I J qs crossing moved) (legal : I.Legal) (edit : LegalReplace I side p L)
    (old : GeneralPosition I.points) (new : GeneralPosition (J).points)
    (dis : Disjoint I.left.toFinset I.right.toFinset)
    (dis' : Disjoint (J).left.toFinset (J).right.toFinset) :
    qs.length ≤ 2*L.length+12 := by
  obtain ⟨_,born,_,eq,_,cap⟩ := edit.equality_damage legal old new dis dis'
  have labels : (qs.map crossing).toFinset = born ∪ moved := by
    apply Finset.coe_injective
    rw [ev.exactSet,Finset.coe_union,eq]
  have card := congrArg Finset.card labels
  rw [List.toFinset_card_of_nodup ev.distinct,List.length_map] at card
  have := Finset.card_union_le born moved
  have := ev.damaged
  omega

def departures (qs : List Ticket) (rs : List SearchResult) :=
  (qs.zip rs).flatMap fun z => z.2.departures.map (fun k => (MergerCharges.sourceAt z.1.query k).pt)

open PointerBridgeSearch

theorem measured (hits : List.Forall₂ Sound qs rs) :
    cost rs = ptrSearchStepClock*((departures qs rs).length+qs.length) +
      (ptrSearchInitClock+28)*qs.length+1 := by
  induction hits with
  | nil => simp [cost,departures]
  | @cons x r qs rs a _ ih =>
    obtain ⟨_,hit⟩ := a
    simp only [cost,List.map_cons,List.sum_cons,Phase.ticks,hit.tests,departures,
      List.zip_cons_cons,List.flatMap_cons,List.length_append,List.length_map,List.length_cons,
      Nat.mul_add,Nat.mul_one] at ih ⊢
    omega

theorem writeAll_outside {i : ℕ} {h : Rows 10} (ne : i ∉ touched qs) :
    (writeAll h qs rs).lookup i = h.lookup i := by
  induction qs generalizing rs h with
  | nil => rfl
  | cons x qs ih =>
    cases rs with
    | nil => rfl
    | cons r rs =>
      change i ∉ x.addr::x.slot::touched qs at ne
      simp only [List.mem_cons,not_or] at ne
      rw [writeAll,ih ne.2.2,commit,Finmap.lookup_erase_ne ne.1,Finmap.lookup_insert_of_ne _ ne.2.1]

theorem written {h : Rows 10} (hits : List.Forall₂ Sound qs rs) (nd : (touched qs).Nodup) :
    List.Forall₂ (fun x r => Sound x r ∧
      (writeAll h qs rs).lookup x.slot = some (contact x r) ∧
      (writeAll h qs rs).lookup x.addr = none) qs rs := by
  induction hits generalizing h with
  | nil => exact .nil
  | @cons x r qs rs hit _ ih =>
    change (x.addr::x.slot::touched qs).Nodup at nd
    simp only [List.nodup_cons,List.mem_cons,not_or] at nd
    rw [writeAll]
    exact .cons ⟨hit,by rw [writeAll_outside nd.2.1,commit,Finmap.lookup_erase_ne
      (Ne.symm nd.1.1),Finmap.lookup_insert],by rw [writeAll_outside nd.1.2,commit,Finmap.lookup_erase]⟩
      (ih nd.2.2)

end Queue

end DCH.Unified.Merger.GuardWindow
