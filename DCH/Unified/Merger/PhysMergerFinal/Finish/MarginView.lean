module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.MarginBasisOf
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
set_option maxRecDepth 4096
set_option maxHeartbeats 800000
open Start Retiring DisjointCoreWindow.TaggedLane Indexing
open ArchivePath
variable {root : ℕ} {I J : Inputs} {K G : Finset Point} {u : Name} {b flip : Bool}
  {p : Point} {xs : List Point} {h f : Heap} {src out : Start.Memory}
  {job : Work root I J K G u b flip p xs h f src out}

namespace Basis
variable (bg : Basis job) {i : ℕ}

theorem view (actual : Built job) (edit : PerturbedEdit I K b p xs J G flip)
    (loc : ∃ tab, Located job tab) (d : Bool) : Retiring.View job d bg.ext := by
  obtain ⟨tab,loc⟩ := loc
  have old := view_ext actual edit d
  refine ⟨old.deck.trans ⟨?_,fun _ mc => .of_eq (bg.cut d _ mc _ List.mem_cons_self)⟩,?_,?_⟩
  · intro r lk
    obtain ⟨q,rd,same⟩ := bg.root_row _ lk
    refine ⟨q,rd,?_⟩
    intro j m
    unfold Retiring.heads at m
    exact same _ (by omega) (by omega)
  · intro c mc
    exact ⟨(bg.cut _ _ mc _ (by simp [Cut.ids])).trans (old.defs c mc).1,
      (bg.cut _ _ mc _ (by simp [Cut.ids])).trans (old.defs c mc).2⟩
  intro v mv
  have keep {i} (a : i = v.addr ∨ i = v.cache) : bg.ext.lookup i = job.ext.lookup i := by
    apply bg.away
    · have m := Legacy.index (.inl rfl) actual edit loc (in_all mv)
      rcases a with rfl|rfl
      · exact m.1
      exact m.2.1
    intro bad
    have m := Legacy.index (.inr (((sites_sub job).flatMap _).subset bad)) actual edit loc (in_all mv)
    exact a.elim (fun e => m.1 e.symm) (fun e => m.2.1 e.symm)
  exact ⟨keep (.inl rfl),keep (.inr rfl)⟩

theorem idle (actual : Built job) (edit : PerturbedEdit I K b p xs J G flip)
    {low : Choice job false} {high : Choice job true}
    (lo : low = .idle job false) (hi : high = .idle job true) :
    Batch low high bg.ext bg := by
  subst low high
  have same : Effect bg.ext bg.ext [] := ⟨rfl,fun _ _ => rfl,by simp⟩
  have views := bg.view actual edit (Margin.Scope.table job)
  exact ⟨rfl,⟨_,same,same⟩,⟨views false,by simp [Clean,Choice.idle]⟩,
    ⟨views true,by simp [Clean,Choice.idle]⟩⟩

end Basis

end DCH.Unified.Merger.PhysMergerFinal.Finish
