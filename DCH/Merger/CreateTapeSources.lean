module

public import Cslib.Algorithms.Lean.TimeM
public import DCH.Merger.CreateTapeRows
import Mathlib.Tactic

/-! A surviving cutting point already has a label on the old scan. Every other new row is a real source vertex obtained from that scan or from a charged three-record jump. -/
@[expose] public section
noncomputable section
namespace DCH.Merger
open Set Overlay CreateShortcuts ShortcutRuns MarkerGap Cslib.Algorithms.Lean
open scoped Classical
variable {S T : Finset Point} {H : Finset Shortcut} {Z : Set ℝ} {a b c : ℝ}
  {E F : Finset Point} {gs hs : List (MarkerGap S T H)}

namespace CreateShortcuts
open ShortcutGuardScan (Ordered Increasing)
variable {l mid r : List CutGuard} {ms : List Point} {blocks : List Block}

variable {K N : Finset Shortcut} {x : ℝ} {old next : List CutGuard} {g : CutGuard}

open ShortcutGuardScan (CutHits)
variable {o : Result × List CutGuard} {p q z : Point} {parts : List (List Point)}

open ApplyShortcuts (facePoint)
open Tape
variable {xs : List Point} {links : CutGuard → Links} {edge : Fields}

theorem Tape.in_pack (ord : Sorted xs) (member : p∈columns (pack links mid xs).ret) :
    p∈xs ∨ ∃g∈mid,p∈(links g).samples := by
  have singles (us : List Point) : columns (us.map single)=us := by
    induction us with
    | nil => rfl
    | cons u us ih => exact congrArg (u :: ·) ih
  induction mid generalizing xs with
  | nil =>
    simp only [ShortcutRuns.pack,TimeM.ret_bind,TimeM.ret_pure,singles] at member
    exact Or.inl member
  | cons guard rest ih =>
    have split (bs cs : List Block) : columns (bs++cs)=columns bs++columns cs := List.flatMap_append
    simp only [ShortcutRuns.pack,TimeM.ret_bind,TimeM.ret_pure,split,singles,jump] at member
    change p∈(before guard xs).taken++((links guard).samples++columns (pack links rest (through guard xs).rest).ret) at member
    rw [(take_spec ord guard).1,(take_spec ord guard).2] at member
    rcases List.mem_append.mp member with left|right
    · exact Or.inl (List.mem_filter.mp left).1
    rcases List.mem_append.mp right with hit|tail
    · exact Or.inr ⟨guard,List.mem_cons_self,hit⟩
    rcases ih (ord.filter _) tail with here|⟨g,mg,here⟩
    · exact Or.inl (List.mem_filter.mp here).1
    · exact Or.inr ⟨g,List.mem_cons_of_mem _ mg,here⟩

theorem Renewed.source_or_saved (result : Renewed Z E gs l mid r o) (plan : MarkerSchedule Z a b E gs)
    (w : Window a b l mid r) (index : Extents T H (l++mid++r))
    (sep : (H : Set Shortcut).PairwiseDisjoint (fun k => k.extent (upperClosure T)))
    (inside : p.1∈Ioo a b) (alive : p∈ClippedChain T (wings l r ∪ o.1.family)) :
    p∈upperVertices T ∨ p∈ClippedChain T H := by
  by_cases hit : ∃g∈o.2,CutHits g p
  · obtain ⟨g,mg,h⟩ := hit
    have tip := face_iff result.index result.separate ((Window.sub ..).subset mg) alive h
    rw [result.writes,Result.index,List.mem_merge] at mg
    rcases mg with saved|fresh
    · have old := result.localRun.origins.sub.subset saved
      exact Or.inr (at_face index sep ((Window.sub ..).subset old) tip)
    obtain ⟨k,hk,rfl⟩ := List.mem_map.mp fresh
    obtain ⟨m,mm,eq⟩ := (result.localRun.origins.chords k).mp hk
    have defn := guardedCut_spec m E (plan.clear _ mm)
    dsimp only at defn
    rw [eq] at defn
    have right : k.height k.right.1=k.right.2 := by
      simp [Shortcut.height,edgeSlope,div_mul_cancel₀ _ (sub_ne_zero.mpr k.ordered.ne')]
    have lo : facePoint k k.left.1=k.left := Prod.ext rfl (by simp [facePoint,Shortcut.height])
    have hi : facePoint k k.right.1=k.right := Prod.ext rfl right
    obtain ⟨u,bound,rfl⟩ := tip_iff.mp tip
    change u=k.left.1 ∨ u=k.right.1 at bound
    left
    change facePoint k u∈upperVertices T
    rcases bound with rfl|rfl
    · rw [lo]
      exact (mem_vertices.mp (List.mem_filter.mp defn.1.left).1).1
    · rw [hi]
      exact (mem_vertices.mp (List.mem_filter.mp defn.1.right).1).1
  exact Or.inl ((Tape.clear_iff (result.newWindow plan w) result.index inside
    (fun g m bad => hit ⟨g,m,bad⟩)).mp alive)

theorem Renewed.origin (result : Renewed Z E gs l mid r o) (plan : MarkerSchedule Z a b E gs)
    (w : Window a b l mid r) (index : Extents T H (l++mid++r))
    (sep : (H : Set Shortcut).PairwiseDisjoint (fun k => k.extent (upperClosure T)))
    (cover : CoversCuts T H a b Z) (table : JumpTable T (l++mid++r) links)
    (ord : Sorted xs) (scan : Scanned T H a b xs)
    (inside : p.1∈Ioo a b) (alive : p∈ClippedChain T (wings l r ∪ o.1.family)) :
    p∈xs ∨ ∃g∈mid,p∈(links g).samples := by
  rcases result.source_or_saved plan w index sep inside alive with real|old
  · have blocks := w.samples index table ord (fun _ h => scan _ (Ioo_subset_Ioc_self h))
    exact in_pack ord (result.sampled plan index sep cover blocks inside real alive)
  exact Or.inl ((scan _ (Ioo_subset_Ioc_self inside)).mpr old)

end CreateShortcuts

end DCH.Merger
