module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.CodecCertificate
public import DCH.Unified.Merger.PhysMergerFinal.Finish.CodecOrdinary
import Mathlib.Tactic

/-! The splice preserves all ordinary support windows and their endpoint guards. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Finish.Codec
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreCreate DisjointCoreWindow SpineCore
open TieBookWrapper (Heap Row Split Mem Code Micro Name)
open FingerTree24Mut (Step)
open PerturbCmp Filter
open scoped Classical
set_option maxRecDepth 4096
set_option maxHeartbeats 800000
variable {h g f : Heap} {root i j : ℕ} {d : Bool} {l r v : Loc} {vs : List Loc}
  {s : Mem} {c : Cut} {x : Data} {pre tail xs ys : List Loc} {row : Row}
  {I : Inputs} {K : Finset Point} {u : Name} {enc : Bool}

open DisjointCoreFront SpineFront CutList
open Start.Bridge
open DCH.Merger.Physical
open DisjointCoreBack LocalSearch GuardWindowBridge Schedule
open DCH.JoinDelete.Physical (Directory)
open DisjointCoreCreate.Bridge (Consecutive from_adjacent)
open Set Overlay
variable {b : Bool} {a : Anchors} {J : Inputs} {G : Finset Point}
  {lo hi : Loc} {pkt : List Point} {y : Data} {τ : Params} {p : Point} {k : ℕ}
  {A B : Inputs} {S T : Finset Point} {o : OwnerRec} {z : SiteData}
  {src dst : Loc} {item : Event} {done_ q : Heap} {D : Directory} {u' : Name}
  {k₁ k₂ : ℕ} {s t : Whole} {win : Hull.Window} {ll rr : Option Refit}
  {stream : List Loc} {α β : ℕ} {idx : IncidentRec} {tab : IncidentTable}
  (w : Repaired root I J K G u b p pkt h g f s t x y a lo hi vs done_ k₁ k₂ ll rr win)


def growLane (pivot : Loc) (patch : List Loc) (z : Loc) : List Loc :=
  if z = pivot then patch else [z]

theorem growLane_fixed (avoid : v ∉ xs) (vs : List Loc) :
    xs.flatMap (growLane v vs) = xs := by
  induction xs with
  | nil => rfl
  | cons z xs ih =>
    obtain ⟨ne,rest⟩ : v ≠ z ∧ v ∉ xs := by simpa using avoid
    rw [List.flatMap_cons,ih rest,growLane,ite_eq_right ne.symm]
    rfl

theorem growLane_head (hd : xs.head? = some l) (diff : l ≠ v) (vs : List Loc) :
    (xs.flatMap (growLane v vs)).head? = some l := by
  cases xs with
  | nil => contradiction
  | cons z xs =>
    cases Option.some.inj hd
    rw [List.flatMap_cons,growLane,ite_eq_right diff]
    rfl

theorem growLane_last (hd : xs.getLast? = some l) (diff : l ≠ v) (vs : List Loc) :
    (xs.flatMap (growLane v vs)).getLast? = some l := by
  obtain ⟨a,rfl⟩ := List.getLast?_eq_some_iff.mp hd
  simp [growLane,diff]

theorem plain_iff (m : z ∈ x.archive d) (off : z.owner = none) : z ∈ History.plain x d :=
  List.mem_filter.mpr ⟨Data.mem_serial.mpr m,by simp [off]⟩

include w
theorem Repaired.splice : y.lane b = (x.lane b).flatMap (growLane a.pivot vs) := by
  obtain ⟨_,_,_,live,_⟩ := w.prepared.inside.layout.physical
  have nd := List.Nodup.of_map Loc.node (TaggedLane.Tagged.nd (xs:=x.lane b) (live.graph.lanes b).tagged)
  obtain ⟨pre,tail,before,after⟩ := w.prepared.model.span
  have pos : x.lane b = (pre ++ [lo]) ++ a.pivot :: hi :: tail := by simp [before]
  rw [pos] at nd
  have first : a.pivot ∉ pre ++ [lo] :=
    fun m => (List.nodup_append.mp nd).2.2 _ m _ List.mem_cons_self rfl
  have last := (List.nodup_cons.mp (List.nodup_append.mp nd).2.1).1
  rw [pos,after,List.flatMap_append,List.flatMap_cons,growLane_fixed first,
    growLane_fixed last,growLane,ite_eq_left rfl,List.append_assoc]

theorem Repaired.index : (Codec.candidate x y ll rr stream).SiteIndex := by
  have old := w.prepared.inside.layout.logical.index
  constructor
  · intro d z mz off
    obtain ⟨z,mz',rfl⟩ := List.mem_map.mp mz
    have clear : z.owner = none := by simpa [revise] using off
    rw [revise_plain _ _ _ clear]
    obtain ⟨pre,tail,span,hd,last⟩ := old.span d z mz' clear
    by_cases eq : d = b
    · subst d
      obtain ⟨lo,hi,avoid⟩ := w.prepared.inside.ordinary mz' clear (plain_iff mz' clear)
      refine ⟨pre.flatMap (growLane a.pivot vs),tail.flatMap (growLane a.pivot vs),?_,?_,?_⟩
      · change y.lane b = _
        rw [w.splice,span,List.flatMap_append,List.flatMap_append,growLane_fixed avoid]
      · simpa only [List.flatMap_append,growLane_fixed avoid] using growLane_head hd lo vs
      simpa only [List.flatMap_append,growLane_fixed avoid] using growLane_last last hi vs
    refine ⟨pre,tail,?_,hd,last⟩
    change y.lane d = _
    have opp : d = !b := by cases b <;> cases d <;> first | rfl | contradiction
    rw [opp,w.prepared.model.other,←opp,span]
  intro d z mz
  obtain ⟨z,mz',rfl⟩ := List.mem_map.mp mz
  exact old.targets d z mz'

end DCH.Unified.Merger.PhysMergerFinal.Finish.Codec
