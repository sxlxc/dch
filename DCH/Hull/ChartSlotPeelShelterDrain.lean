module

public import DCH.Hull.ChartSlotPeelShelterReady
public import DCH.JoinDelete.ExtractorRouteCascadeDelete
import Mathlib.Tactic

/-! Recover each intermediate route invariant from the stack execution itself. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Grove.Peeling
open PointerMachine HeapFrame JoinDelete.Physical
open Merger.Physical (Cell Base)
open Merger.Physical.SourceSplice (setField set_keys Chain.hasPayload)
open Merger.Physical.PaperReplace.Direct.Junction.Gaps
open JoinDelete.Physical.ExtractorGate.Routed
open JoinDelete.Physical.ExtractorGate.Routed.Site
open JoinDelete.Physical.ExtractorMove (Local)
open JoinDelete.Physical.ForkPath.Borrowed.Compact
open scoped Classical

namespace Shelter
variable {G h k : Rows 9} {x y x' y' : Site} {D : JoinDelete.Physical.Directory}
    {l r l₀ i j : ℕ} {pre post A B ys : List Cell} {pivot : Cell}
    {F R U : Finset Point} {live : Point → Bool} {sd d : Bool}
    {src dst next z : Entry} {w u v t : Local} {ans out : Merger.CallResult Cache}
    {slots updated : Point → List ℕ} {cost peak : ℕ}
local notation "leaf_" => pre++pivot::post
local notation "prior_" => Shelter G h x l₀ (leaf_) slots
local notation "old_" => Signalled D h x y F slots l r l₀ (leaf_) R U sd d live
local notation "mask_" => Marked D x.heap F (leafPoints (leaf_)∪R∪U) pivot.point live src next
local notation "exit_" => Exited D h x y F slots l r l₀ pre pivot post R U sd d
  src u i j w t v x' y' ans out A B dst

local notation "dispatch_" => Dispatch D h x y F slots l r l₀ pre pivot post R U sd d live src
  k x' y' updated ys z B cost peak

theorem next_signals (old : old_) (call : dispatch_) :
    Site.Signalled D k x' y' F updated l r l₀ ys R U sd d (JoinDelete.markBit live pivot.point) ∧
    z.heap=x'.heap := by
  cases call with
  | visible exec => exact ⟨exec.ready,rfl⟩
  | hidden miss step _ =>
    refine ⟨⟨?_,old.homes,step.flags.change ?_⟩,rfl⟩
    · have hit : pivot.point∈leafPoints (leaf_) :=
        List.mem_toFinset.mpr (List.mem_map_of_mem (List.mem_append_right _ List.mem_cons_self))
      have inside := old.path.cover (Finset.mem_union_left _ (Finset.mem_union_left _ hit))
      rw [step.heap]
      exact (old.path.index.mark_bits old.homes inside).active old.path
    intro q _
    exact ⟨And.right,fun h => ⟨fun eq => miss (eq ▸ h),h⟩⟩

variable {route : Site.Route} {cur mid last : Site.Cursor} {p : Point}
  {todo acc result : List ℕ} {limit time nodes : ℕ}

theorem next_valid (ok : route.Valid live cur) (run : route.call live cur p last A) :
    route.Valid (JoinDelete.markBit live p) last := by
  obtain ⟨pre,pivot,post,_,_,eq,rfl,call,_⟩ := run
  have old := ok.1
  rw [eq] at old
  exact next_signals old call

theorem probed (ok : route.Valid live cur) (run : route.call live cur p last A)
    (test : route.Probe cur p true) : JoinDelete.markBit live p=live := by
  obtain ⟨pre,pivot,post,_,_,eq,rfl,_⟩ := run
  have hit : pivot.point∈leafPoints cur.cells := by
    rw [eq]
    exact List.mem_toFinset.mpr (List.mem_map_of_mem (List.mem_append_right _ List.mem_cons_self))
  have inside := ok.1.path.cover (Finset.mem_union_left _ (Finset.mem_union_left _ hit))
  obtain ⟨a,go,_,_,hd⟩ := route.probe ok inside .nil
  obtain ⟨b,done_,_,_,bit⟩ := test .nil
  rw [LocatorStack.same_end go done_] at hd
  have dead : live pivot.point=false := by
    by_contra! bad
    simp [bad,JoinDelete.Physical.flag] at hd
    cases hd.symm.trans bit
  funext q
  by_cases eq : q=pivot.point <;> simp [JoinDelete.markBit,eq,dead]

theorem On.drain (old : On G route cur) (ok : route.Valid live cur)
    (run : Drain route live limit cur todo acc last result time nodes) :
    On G route last ∧ route.Valid live last := by
  induction run with
  | done _ => exact ⟨old,ok⟩
  | keep _ _ _ ih => exact ih old ok
  | drop _ test call _ _ _ ih =>
    have valid := next_valid ok call
    rw [probed ok call test] at valid
    exact ih (old.call ok call) valid

end Shelter

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Grove.Peeling
