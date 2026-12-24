module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.NormalizeSpace
public import DCH.Unified.Merger.PhysMergerFinal.Finish.ReverseProgram
public import DCH.Unified.Merger.PhysMergerFinal.Reverse.Index.Program
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Finish
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreBack DisjointCoreFront DisjointCoreWindow PerturbCmp Filter
open SpineCore SpineBack MergerBands
open DCH.JoinDelete.Physical (Directory)
open TieBookWrapper (Heap Name Split volume values delivered)
open scoped Classical
open Start.Launch (StageWidth Report Register Refreshed)
set_option maxRecDepth 4096
set_option maxHeartbeats 800000
variable {root : ℕ} {I J : Inputs} {K G : Finset Point} {u : Name} {b flip : Bool}
  {p : Point} {xs : List Point} {h f : Heap} {src out : Start.Memory} {mid : Start.CursorMem}
  {job : Start.Work root I J K G u b flip p xs h f src out}
open Start
open Start.Refinement (First RunMem Slots arena active)
open TwoPhaseEngine
open DisjointCoreTwoPhase (R_tp port saved)
open GuardWindowBridge.Schedule (Event)
variable {a : Start.Enclosed job mid} {target : RunMem} {elapsed : ℕ} {τ : Params}
  {N : ℕ} {events : List Event} {div : Heap}
open SplitterFast (fastSplitter)

theorem band_count {es : List Reverse.Entry} :
    es.length ≤ (es.flatMap Reverse.Entry.ids).length := by
  induction es with
  | nil => simp
  | cons e es ih =>
    have h : 1 ≤ e.ids.length := by
      cases e <;> simp [Reverse.Entry.ids,SiteData.ids]
    rw [List.length_cons,List.flatMap_cons,List.length_append]
    omega

theorem room_for_entries (first : First a target elapsed τ) :
    first.entries.length + f.keys.card ≤ target.size := by
  obtain ⟨g,sp,keys⟩ := first.ordered.sheet.rows.split
  have size := sp.size
  rw [keys,List.toFinset_card_of_nodup first.ordered.sheet.rows.unique] at size
  have sub : f.keys ⊆ (Refinement.rack job first.pass.events first.divHeap).keys := by
    intro i m
    rw [Finmap.mem_keys]
    exact Finmap.mem_union.mpr (.inr (Finmap.mem_union.mpr (.inr
      (Finmap.mem_union.mpr (.inr (Finmap.mem_keys.mp m))))))
  exact (Nat.add_le_add band_count (Finset.card_le_card sub)).trans size.ge

def workspace (A c : ℕ) := 7*A + 27 + (6+c)*(15+3*A) + c*(15+3*A)

private theorem charge {A c m n k : ℕ} (pos : 1 ≤ m) (hn : n ≤ m) (hk : k ≤ A*m) :
    let j := 5*(n+2)+3*k
    4*k + 4 + (10+4*n+3*k+((6+c)*j+6+c*j)+n+2) ≤ workspace A c*m := by
  intro j
  have cap : j ≤ (15+3*A)*m := by
    rw [Nat.add_mul,Nat.mul_assoc]
    unfold j
    omega
  have l := Nat.mul_le_mul_left (6+c) cap
  have r := Nat.mul_le_mul_left c cap
  unfold workspace
  conv_rhs => rw [Nat.add_mul,Nat.add_mul,Nat.add_mul,Nat.mul_assoc,Nat.mul_assoc,Nat.mul_assoc]
  omega

def secondSpace (C : ℕ) := C + workspace (peak 0) fastSplitter.C

def ceiling (C : ℕ) := 3 * (secondSpace C + peak 0)

theorem peak_ceiling (C : ℕ) : peak 0 ≤ ceiling C := by unfold ceiling;omega

private theorem combined {C a b m size n k f : ℕ} (bound : size ≤ a*m+f)
    (step : 4*n+4+k ≤ b*m) : size + 4*n + 4 + k ≤ (C+b+a)*m+f := by
  rw [Nat.add_mul,Nat.add_mul];omega

theorem second_peak (first : First a target elapsed τ)
    (bound : target.size ≤ peak 0 * (volume I + xs.length) + f.keys.card) (C : ℕ) :
    target.size + 4*first.entries.length + 4 + Reverse.Indexed.slack xs.length first.entries.length ≤
      (secondSpace C + peak 0) * (volume I + xs.length) + f.keys.card := by
  have cap := Nat.le_of_add_le_add_right ((room_for_entries first).trans bound)
  have h : 4*first.entries.length + 4 + Reverse.Indexed.slack xs.length first.entries.length ≤
      workspace (peak 0) fastSplitter.C * (volume I + xs.length) :=
    charge (by unfold volume;omega) (Nat.le_add_left ..) cap
  exact combined (C:=C) bound h

theorem swept_peak (first : First a target elapsed τ)
    (bound : target.size ≤ peak 0 * (volume I + xs.length) + f.keys.card) (C n : ℕ)
    (init : n ≤ target.size + 4*first.entries.length + 4) :
    let k := Reverse.Indexed.slack xs.length first.entries.length
    n + k + 2*(n + k - f.keys.card) ≤ ceiling C * (volume I + xs.length) + f.keys.card := by
  have cap := second_peak first bound C
  rw [ceiling,Nat.mul_assoc]
  intro k
  unfold k
  omega

end DCH.Unified.Merger.PhysMergerFinal.Finish
