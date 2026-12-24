module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.PinEraseFrame
public import DCH.Unified.Merger.PhysMergerFinal.Selective.Density
import Mathlib.Tactic

/-! A filtered interval bound guarantees inclusion in one of the saved wings. -/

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

open Overlay Historical PhysMergerStep
open CertRefine.Seed (Contains)
open DisjointCoreBack.Hull
open Start.Probe (TableWidth TableMem)
open TwoPhaseEngine.FrontWire (Source Load)
namespace PinUndo
variable {d : Bool} {z : SiteData} {τ : Params}

open TieBookWrapper (Row)
variable {m : Reader} {vs' : View} {v : Loc} {g before : Heap}
set_option maxRecDepth 16384
set_option maxHeartbeats 1000000

open PinCourse Set SpineCore.Init
variable {x : Data} {w : Loc} {t : Params} {A : Inputs} {c : Columns}

def intervalSize (x : Data) (t : Params) (d : Bool) (v w : Loc) :=
  ((x.lane d).filter fun y => decide (Enabled x y ∧
    min (v.eval t).1 (w.eval t).1 ≤ (y.eval t).1 ∧
    (y.eval t).1 ≤ max (v.eval t).1 (w.eval t).1)).length


theorem mem_take {α : Type} {l r : List α} {a : α} {n : ℕ} (small : l.length < n) :
    a ∈ (l ++ a::r).take n := by
  induction l generalizing n with
  | nil => cases n <;> simp_all
  | cons u l ih =>
    cases n with
    | zero => omega
    | succ n => exact List.mem_cons_of_mem _ (ih (by simpa using small))

theorem forward_mem {pre post : List Loc} (p : x.lane d = pre ++ w::post)
    (ord : (x.lane d).Pairwise (fun a b => (a.eval t).1 < (b.eval t).1))
    (mv : v ∈ post) (act : Enabled x v) (size : intervalSize x t d v w ≤ wingWidth) :
    v ∈ (post.filter (visible x)).take wingWidth := by
  obtain ⟨l,r,rfl⟩ := List.append_of_mem mv
  have yes : visible x v = true := decide_eq_true act
  rw [List.filter_append,List.filter_cons_of_pos yes]
  apply mem_take
  let include_ : Loc → Bool := fun y => decide (Enabled x y ∧
    min (v.eval t).1 (w.eval t).1 ≤ (y.eval t).1 ∧
    (y.eval t).1 ≤ max (v.eval t).1 (w.eval t).1)
  have plus : include_ v = true := decide_eq_true ⟨act,min_le_left _ _,le_max_left _ _⟩
  have inside : l.filter (visible x) = l.filter include_ := by
    apply List.filter_congr
    intro y my
    rw [p] at ord
    obtain ⟨step,same⟩ := List.pairwise_cons.mp (List.pairwise_append.mp ord).2.1
    have hi := (List.pairwise_append.mp same).2.2 _ my v List.mem_cons_self
    have lo := step _ (List.mem_append_left _ my)
    have a := (min_le_right (v.eval t).1 _).trans lo.le
    have b := hi.le.trans (le_max_left _ (w.eval t).1)
    simp only [visible,include_,a,b,and_self,and_true]
  change ((x.lane d).filter include_).length ≤ _ at size
  rw [p,List.filter_append,List.filter_cons,List.filter_append,List.filter_cons_of_pos plus] at size
  rw [inside]
  split at size <;> simp only [List.length_append,List.length_cons] at size <;> omega

theorem backward_mem {pre post : List Loc} (p : x.lane d = pre ++ w::post)
    (ord : (x.lane d).Pairwise (fun a b => (a.eval t).1 < (b.eval t).1))
    (mv : v ∈ pre) (act : Enabled x v) (size : intervalSize x t d v w ≤ wingWidth) :
    v ∈ (pre.filter (visible x)).reverse.take wingWidth := by
  obtain ⟨l,r,rfl⟩ := List.append_of_mem mv
  have yes : visible x v = true := decide_eq_true act
  rw [List.filter_append,List.filter_cons_of_pos yes,List.reverse_append,List.reverse_cons,
    List.append_assoc,List.singleton_append]
  apply mem_take
  let include_ : Loc → Bool := fun y => decide (Enabled x y ∧
    min (v.eval t).1 (w.eval t).1 ≤ (y.eval t).1 ∧
    (y.eval t).1 ≤ max (v.eval t).1 (w.eval t).1)
  have plus : include_ v = true := decide_eq_true ⟨act,min_le_left _ _,le_max_left _ _⟩
  have inside : r.filter (visible x) = r.filter include_ := by
    apply List.filter_congr
    intro y my
    rw [p] at ord
    have hi := (List.pairwise_append.mp ord).2.2 y
      (List.mem_append_right _ (.tail _ my)) w List.mem_cons_self
    have lo := (List.pairwise_cons.mp
      (List.pairwise_append.mp (List.pairwise_append.mp ord).1).2.1).1 _ my
    have a := (min_le_left _ (w.eval t).1).trans lo.le
    have b := hi.le.trans (le_max_right (v.eval t).1 _)
    simp only [visible,include_,a,b,and_self,and_true]
  change ((x.lane d).filter include_).length ≤ _ at size
  rw [p,List.filter_append,List.filter_append,List.filter_cons_of_pos plus] at size
  rw [inside,List.length_reverse]
  simp only [List.length_append,List.length_cons] at size
  omega

end PinUndo
end DCH.Unified.Merger.PhysMergerFinal.Finish
