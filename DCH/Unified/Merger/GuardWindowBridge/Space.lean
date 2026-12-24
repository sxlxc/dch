module

public import DCH.Unified.Merger.GuardWindowBridge.Paid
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
open MergerCharges
variable {I : Inputs} {side : Bool} {v : SpliceView} {L : List Point} {a : Damage}
    {qs : List Queue.Ticket} {rs : List SearchResult} {d : Directory} {dir phi : ℕ}
    {loc : LocatorTable} {owned : Rows 10}
local notation "J" => I.replace side v.old L
local notation "M" => 1 + List.length (Inputs.left I) + List.length (Inputs.right I) + List.length L

def peak (s n r : ℕ) (x y : Direction.Plan) :=
  s+4*n+64+4*(x.w.size+y.w.size)+2*r

theorem space {s scratch : ℕ} (frame : Rows 10) (rep : MergerRep d dir I loc phi owned)
    (start : s ≤ owned.keys.card+scratch*(M)+frame.keys.card)
    {base h pool} {x y : Direction.Plan}
    (edit : Dispatch.Edit I side v.old L) (family : Family I side v L a qs)
    (tape : Queue.Tape h base pool qs) (hit : List.Forall₂ Queue.Sound qs rs)
    (sizes : x.w.size+y.w.size ≤ 432*(1+L.length)) :
    peak s L.length (I.report J).length x y ≤ spaceRate 656 14 (scratch+64)*(M)+frame.keys.card := by
  cases rs with
  | nil =>
    have live := rep.live_space.trans (Nat.mul_le_mul_left MergerReplace.C
      (show 1+I.left.length+I.right.length ≤ (M) by omega))
    have := report_space (I:=I) (side:=side) (p:=v.old) (L:=L)
    unfold peak spaceRate
    simp only [Nat.add_mul]
    omega
  | cons r rs =>
    have m := moves family edit.legal edit.edit edit.gp edit.gp' edit.dis edit.dis'
      tape hit ∅ ∅
    have le : r.departures.length ≤ (Queue.departures qs (r::rs)).length := by
      cases hit
      simp [Queue.departures]
    obtain ⟨A,B,l,g,_,eq⟩ := disjoint_charges (I:=I) (K:=J) (L:=L) (old:=∅) (new:=∅)
    rw [← eq] at m
    let w : Renew.Window := ⟨x.w.guards++y.w.guards,x.w.markers++y.w.markers,
      x.w.vertices++y.w.vertices,x.w.gaps++y.w.gaps⟩
    have total : w.size = x.w.size+y.w.size := by
      simp only [w,Renew.Window.size,List.length_append];omega
    apply replace_space_bound (r:=r) (w:=w) frame rep l g _
      (Nat.zero_le _) (Nat.zero_le _) le_rfl (Nat.zero_le _) (Nat.zero_le _) le_rfl
      (le_refl ((scratch+64)*(M)))
    · rw [total,Nat.add_mul scratch];unfold peak;omega
    rw [total];omega

end Billing

end DCH.Unified.Merger.GuardWindowBridge
