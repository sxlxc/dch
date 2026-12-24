module

public import DCH.Unified.Merger.GuardWindow.Potential
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.GuardWindow
open PointerMachine HeapFrame DCH.Merger DCH.Merger.Physical DCH.Unified.JoinDelete
open DCH.JoinDelete.Physical (Directory)
open MergerReplace CertRefine PerturbCmp Filter PhysMergerImpl MergerBands
open FingerTree24Mut (Step)
open scoped Classical


namespace Window
open MergerCharges
variable {d : Directory} {I : Inputs} {loc : LocatorTable} {side : Bool} {p : Point} {L : List Point}
    {old new : Finset Point} {x : Window d I loc side p L} {rs : List SearchResult}
local notation "J" => I.replace side p L
local notation "N" => 1 + List.length L + List.length (Inputs.report I J)

local notation "M" => 1 + List.length (Inputs.left I) + List.length (Inputs.right I) + List.length L

def total (x : Window d I loc side p L) : Renew.Window :=
  ⟨x.a.w.guards++x.b.w.guards,x.a.w.markers++x.b.w.markers,
    x.a.w.vertices++x.b.w.vertices,x.a.w.gaps++x.b.w.gaps⟩

theorem total_size : x.total.size = x.a.w.size+x.b.w.size := by
  simp only [total,Renew.Window.size,List.length_append];omega

/-- Both polarities can coexist with the returned packet. The initial
queue heap includes the caller's frame exactly once. -/
theorem space {k f c scratch dir phi : ℕ} {owned : Rows 10}
    (frame : Rows 10) (rep : MergerRep d dir I loc phi owned)
    (legal : I.Legal) (edit : LegalReplace I side p L) (data : Match x old new k f)
    (hits : List.Forall₂ Queue.Sound x.batch.qs rs)
    (small : x.residual rs old new ≤ c*(N))
    (start : x.batch.heap.keys.card ≤ owned.keys.card+scratch*(M)+frame.keys.card) :
    x.peak ≤ spaceRate (baseCost k f c) (perDrop k) scratch * (M) + frame.keys.card := by
  obtain ⟨A,B,left,right,_,_,bill⟩ := cover legal edit data small
  cases rs with
  | cons r rs =>
    have le : r.departures.length ≤ (Queue.departures x.batch.qs (r::rs)).length := by
      generalize x.batch.qs = qs at hits ⊢
      cases hits
      simp [Queue.departures]
    have b : x.total.size + r.departures.length ≤
        baseCost k f c*(N)+perDrop k*(A.card+B.card) := by
      rw [total_size];unfold volume at bill;omega
    exact replace_space_bound frame rep left right b
      (Nat.zero_le _) (Nat.zero_le _) le_rfl (Nat.zero_le _) (Nat.zero_le _) le_rfl
      (le_refl (scratch*(M))) (by rw [total_size];unfold peak limit;omega)
  | nil =>
    have card := charges_space left right
    have repSize := report_space (I:=I) (side:=side) (p:=p) (L:=L)
    have live := rep.live_space.trans (Nat.mul_le_mul_left MergerReplace.C
      (show 1+I.left.length+I.right.length ≤ (M) by omega))
    have cap := bill.trans (Nat.add_le_add
      (Nat.mul_le_mul_left _ (show (N) ≤ 2*(M) by omega))
      (Nat.mul_le_mul_left _ (show A.card+B.card ≤ (M) by omega)))
    rw [← Nat.mul_assoc,Nat.mul_comm _ 2] at cap
    unfold peak limit spaceRate
    simp only [Nat.add_mul,Nat.mul_assoc 4,Nat.mul_assoc 2]
    rw [Nat.mul_assoc 2] at cap
    unfold volume at cap
    omega

end Window

end DCH.Unified.Merger.GuardWindow
