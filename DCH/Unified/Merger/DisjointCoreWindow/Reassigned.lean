module
public import DCH.Unified.Merger.DisjointCoreWindow.OwnerExpiry
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreWindow
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront PerturbCmp
open TieBookWrapper (Heap Row Split Name volume)
open scoped Classical

open ArchivePath
namespace CutList

open Filter Scrubbing
open DCH.JoinDelete.Physical (Directory)

def assigned (x : Data) (lo p hi v : Loc) : Loc :=
  {v with shortcut := match winnerWord x lo p hi v.point with
    | .ptr i => some i
    | _ => none}

variable {D : Directory} {r cost : ℕ} {I J : Inputs} {K G : Finset Point} {u : Name}
  {b d flip : Bool} {p : Point} {xs : List Point} {h f : Heap} {s v : Store R_win 10}
  {pkt : Word} {x : Data} {a : Anchors} {lo hi : Loc} {pre vs post : List Loc}
  {gone : Finset Cut} {τ : Params}

theorem assigned_iff {w : Loc} {i : ℕ} :
    (assigned x lo a.pivot hi w).shortcut = some i ↔ winnerWord x lo a.pivot hi w.point = .ptr i := by
  unfold assigned
  cases winnerWord x lo a.pivot hi w.point <;> simp

theorem assigned_points :
    (vs.map (assigned x lo a.pivot hi)).map Loc.point = vs.map Loc.point := by
  rw [List.map_map];rfl

def CurrentOwners (τ : Params) (y : Data) (d : Bool) :=
  ∀ w ∈ y.lane d, ∀ c ∈ y.cuts d, w.shortcut = some c.addr ↔ Above τ c w.point

theorem current_owners
    (old : x.lane b = pre ++ a.pivot :: post)
    (pts : vs.map Loc.point = packet flip b xs)
    (own : ∀ q ∈ packet flip b xs, ∀ c ∈ x.cuts b,
      winnerWord x lo a.pivot hi q = .ptr c.addr ↔ Above τ c q)
    (dir : Direction τ I x d) (gone : Finset Cut) (s : Store R_win 10) :
    CurrentOwners τ (exteriorData x s b
      (pre ++ vs.map (assigned x lo a.pivot hi) ++ post) gone) d := by
  intro w mw c mc
  obtain ⟨k,mk,rfl⟩ := List.mem_map.mp mc
  have m := (retained_mem.mp mk).1
  by_cases e : d = b
  · subst d
    simp only [exteriorData,ite_true,List.mem_append] at mw
    rcases mw with (l|mid)|r
    · exact dir.owners _ (old.symm ▸ List.mem_append_left _ l) k m
    · obtain ⟨z,mz,rfl⟩ := List.mem_map.mp mid
      rw [assigned_iff]
      exact own _ (pts ▸ List.mem_map_of_mem mz) k m
    exact dir.owners _ (old.symm ▸ List.mem_append_right _ (.tail _ r)) k m
  exact dir.owners _ (by simpa [exteriorData,e] using mw) k m

theorem assigned_source
    (out : CleanSplice D r I K u cost b p xs J G flip pkt h f x a lo hi v)
    (edit : PerturbedEdit I K b p xs J G flip)
    (old : x.lane b = pre ++ a.pivot :: post)
    (pts : vs.map Loc.point = packet flip b xs) (gone : Finset Cut) (s : Store R_win 10) :
    ∀ᶠ τ in levels, ∀ d,
      let y := exteriorData x s b (pre ++ vs.map (assigned x lo a.pivot hi) ++ post) gone
      (y.lane d).map (Loc.eval τ) = (painted τ J G).side d ∧ CurrentOwners τ y d := by
  obtain ⟨_,_,_,_,_,_,st,_⟩ := out.state
  obtain ⟨_,_,_,_,prep,_⟩ := st.stage.history
  filter_upwards [edit.geometry,prep.logic.cert,allOwners out edit] with τ geom cert owners
  intro d
  have dir := cert.directions d
  refine ⟨?_,current_owners old pts owners dir gone s⟩
  obtain ⟨step,_⟩ := geom
  by_cases e : d = b
  · subst d
    have point : a.pivot.eval τ = TieBookWrapper.winner τ I K p := by
      rw [Loc.eval,prep.point,TieBookWrapper.winner,Function.comp_apply,Tie.key,edit.pivot.2.1]
      cases b <;> by_cases m : p ∈ K <;> simp [real,TaggedPoint.eval,Tie.mark,m]
    rw [← point] at step
    have source := dir.source
    rw [old,List.map_append,List.map_cons] at source
    have inc := (BaseChain.of_canonical (step.legal.side_canonical b)).increasing
    rw [← source] at inc
    have off : a.pivot.eval τ ∉ pre.map (Loc.eval τ) := fun m =>
      ((List.pairwise_append.mp inc).2.2 _ m _ List.mem_cons_self).false
    have raw : (painted τ J G).side b =
        splice (a.pivot.eval τ) ((packet flip b xs).map (TaggedPoint.eval τ))
          ((painted τ I K).side b) := by rw [← step.result];cases b <;> rfl
    have patch : (vs.map (assigned x lo a.pivot hi)).map (Loc.eval τ) =
        (packet flip b xs).map (TaggedPoint.eval τ) := by rw [← pts,List.map_map,List.map_map];rfl
    simp only [exteriorData,ite_true,List.map_append,patch,raw,← source,splice_at _ _ _ _ off]
  simpa [exteriorData,e,ticket_other step e] using dir.source

end CutList
end DCH.Unified.Merger.DisjointCoreWindow
