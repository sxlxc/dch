module
public import DCH.Unified.Merger.PhysMergerFinal.Selective.Marks
public import DCH.Unified.Merger.PhysMergerFinal.Selective.Refresh
import Mathlib.Tactic

/-! Each ordinary site has at most 16 clipped columns and therefore at most 33 enabled outer vertices. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Selective
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore PerturbCmp Filter DisjointCoreWindow SpineCore SpineCore.Init SpineBack
open TieBookWrapper (Heap Row Split Name Mem Micro Code)
open MergerBands
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
variable {x : Data} {base g h f k : Heap} {r : ℕ} {tab : IncidentTable}
  {τ : Params} {c : Columns} {I A : Inputs} {G : Finset Point} {u : Name} {d : Bool}
  {w : SpineBack.Window}
open Pin
variable {s y : Machine} {v : Loc} {z : SiteData} {vs more : List Loc} {zs l post : List SiteData}

open Set Overlay
variable {L R : ℝ}

theorem visible_count (graph : Graph x r base) (m : Cross.Model τ A I x c)
    (sub : vs.Sublist (x.lane d))
    (bounds : ∀ v ∈ vs, Enabled x v ∧ (v.eval τ).1 ∈ Icc L R) :
    vs.length ≤ 2 * DCH.Merger.closedColumns
      (UpperChain (discretize (A.side d).toFinset (x.family τ d))) L R + 1 := by
  obtain ⟨xs,sorted,marks,len⟩ := gather vs ((increasing m d).sublist sub)
    (fun _ u _ v lt => landmark graph m (sub.subset u) (sub.subset v) lt (bounds _ v).1)
    (fun _ n => (bounds _ n).2)
  have nd : xs.Nodup := sorted.imp (fun lt eq => lt.ne (congrArg Prod.fst eq))
  rw [DCH.Merger.closedColumns,List.countP_eq_length_filter]
  apply len.trans
  apply Nat.add_le_add_right
  apply Nat.mul_le_mul_left
  apply List.Nodup.length_le_of_subset nd
  intro z mz
  obtain ⟨hit,in_⟩ := marks _ mz
  apply List.mem_filter.mpr
  exact ⟨mem_upperChain.mpr (by simpa only [upperVertices,discretize_exact,ClippedChain] using hit),
    decide_eq_true in_⟩

theorem small (cert : Certificate τ A x) (graph : Graph x r base) (m : Cross.Model τ A I x c) (p : History.Paired τ A x d)
    (mz : z ∈ spine x) (diff : d ≠ z.polarity) :
    inside x τ c z (x.lane d) ≤ 33 := by
  have size := clipped cert m p mz diff
  unfold inside
  apply le_trans _ (Nat.add_le_add_right (Nat.mul_le_mul_left 2 size) 1)
  apply visible_count graph m List.filter_sublist
  intro v mv
  obtain ⟨en,lo,hi⟩ := of_decide_eq_true (List.mem_filter.mp mv).2
  exact ⟨en,lo,hi.le⟩

theorem small_bill (cert : Certificate τ A x) (graph : Graph x r base) (m : Cross.Model τ A I x c)
    (p : History.Paired τ A x d) (sub : zs ⊆ spine x) :
    bill x τ c d zs ≤ 1035 * zs.length := by
  induction zs with
  | nil => simp [bill]
  | cons z zs ih =>
    have h : room x τ c d z ≤ 1035 := by
      have mz := sub List.mem_cons_self
      unfold room
      split
      · decide
      rename_i diff
      exact Nat.add_le_add_right (small cert graph m p mz diff) 1002
    have rest := ih (fun _ n => sub (List.mem_cons_of_mem _ n))
    simp only [bill,List.map_cons,List.sum_cons,List.length_cons,Nat.mul_succ] at *
    omega

theorem bounded (graph : Graph x r base) (logic : Logical x I G u)
    (order : spine x = w.sites.full) : Bounded x w I G := by
  filter_upwards [logic.cert,models logic, History.from_logical logic false, History.from_logical logic true]
    with τ cert m a b d
  have p : History.Paired τ (painted τ I G) x d := by cases d <;> assumption
  have sub : w.sites.mid ⊆ spine x := by
    intro z mz
    simp [order,Slice.full,mz]
  exact (small_bill cert graph m p sub).trans (Nat.mul_le_mul_right _ (by decide))

end DCH.Unified.Merger.PhysMergerFinal.Selective
