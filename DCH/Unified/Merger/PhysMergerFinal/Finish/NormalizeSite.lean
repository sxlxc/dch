module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.NormalizeOutput
public import DCH.Unified.Merger.TwoPhaseEngine.RetainedRegion
import Mathlib.Tactic

/-! Replacing a splitter changes just the handle word in the site header. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Finish
namespace Normal
open PointerMachine HeapFrame DCH.Merger
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open TieBookWrapper (Heap Row Split)
open CertRefine hiding Program Mem Row
open FingerTree24Mut (Step)
open SplitterFast TwoPhaseEngine Fusion
open DCH.Unified.JoinDelete
open scoped Classical

variable {s t : State} {f g h : Heap} {z y : SiteData} {p q r : Word}
  {xs ys zs : List SiteData}
set_option maxRecDepth 4096
set_option maxHeartbeats 500000

def revise (z : SiteData) (w : Word) (phi : ℕ) (g : Heap) : SiteData :=
  { z with handle := w, splitterPhi := phi, storage := g }

def Change (z y : SiteData) : Prop :=
  ∃ w phi g, y = revise z w phi g ∧ Safe w z.entries phi g ∧ Firm w g ∧
    ∀ c, fastSplitter.closed z.handle z.entries c z.splitterPhi z.storage →
      Result w z.entries c phi g

theorem Change.addr (a : Change z y) : y.addr = z.addr := by
  obtain ⟨_,_,_,rfl,_⟩ := a
  rfl

theorem Change.safe (a : Change z y) : Safe y.handle y.entries y.splitterPhi y.storage := by
  obtain ⟨_,_,_,rfl,ok,_⟩ := a
  exact ok

theorem Change.firm (a : Change z y) : Firm y.handle y.storage := by
  obtain ⟨_,_,_,rfl,_,ok,_⟩ := a
  exact ok

theorem header (z : SiteData) (w p q : Word) (phi : ℕ) (g : Heap) :
    Function.update (siteRow z p q) 4 w = siteRow (revise z w phi g) p q := by
  funext i
  fin_cases i <;> rfl

theorem retained (reg : Region h f z.ids) (sp : Split h z.storage g) :
    Region g f (z.addr :: descriptors z) ∧
      ∀ i ∈ z.addr :: descriptors z, g.lookup i = h.lookup i := by
  change Region h f ((z.addr :: descriptors z) ++ z.storage.keys.toList) at reg
  refine ⟨reg.move.pop sp,?_⟩
  intro i m
  have off := (List.nodup_append.mp reg.unique).2.2 _ m i
  rw [sp.eq,Finmap.lookup_union_right (show i ∉ z.storage from fun me =>
    off (Finset.mem_toList.mpr (Finmap.mem_keys.mpr me)) rfl)]

theorem changed {w : Word} {phi : ℕ} {a k : Heap}
    (clean : Clean h z) (lk : h.lookup z.addr = some (siteRow z p q))
    (reg : Region h f z.ids) (before : Split h z.storage g)
    (after : Split k a g) (edit : Change z (revise z w phi a)) :
    let y := revise z w phi a
    let u := k.insert z.addr (siteRow y p q)
    Region u f y.ids ∧ Clean u y ∧ u.lookup y.addr = some (siteRow y p q) := by
  obtain ⟨rest,hold⟩ := retained reg before
  have part := (rest.push after).move
  let y := revise z w phi a
  let u := k.insert z.addr (siteRow y p q)
  have rd (i) (m : i ∈ z.addr :: descriptors z) : k.lookup i = h.lookup i := by
    obtain ⟨r,look⟩ := Finmap.mem_iff.mp ((rest.domain i).mpr (.inl m))
    exact ((swapSplit after).read look).trans (look.symm.trans (hold _ m))
  have key : z.addr ∈ k := Finmap.mem_of_lookup_eq_some ((rd _ List.mem_cons_self).trans lk)
  have unch (i) (m : i ∈ descriptors z) : u.lookup i = h.lookup i :=
    (Finmap.lookup_insert_of_ne _ (show i ≠ z.addr from fun eq =>
      (List.nodup_cons.mp rest.unique).1 (eq ▸ m))).trans (rd _ (.tail _ m))
  have final : Region u f y.ids := by
    refine part.update ?_ ?_
    · ext i
      rw [Finmap.mem_keys,Finmap.mem_keys,show u = k.insert _ _ from rfl,Finmap.mem_insert]
      exact or_iff_right_of_imp (fun eq => eq.symm ▸ key)
    intro i m
    exact Finmap.lookup_insert_of_ne _ (show i ≠ z.addr from fun eq =>
      rest.free _ List.mem_cons_self (eq ▸ m))
  refine ⟨final,⟨⟨p,q,Finmap.lookup_insert _⟩,(unch _ (by simp [descriptors,revise])).trans clean.low,
    (unch _ (by simp [descriptors,revise])).trans clean.high,?_,?_,clean.suspended.1,?_⟩,Finmap.lookup_insert _⟩
  · intro l m
    refine (unch _ ?_).trans (clean.lines l m)
    change l ∈ z.lo.line ∨ l ∈ z.hi.line at m
    rcases m with e|e
    · simp [descriptors,show z.lo.line = some l from e]
    simp [descriptors,show z.hi.line = some l from e]
  · intro i row look
    refine (Finmap.lookup_insert_of_ne _ ?_).trans (after.read look)
    rintro rfl
    exact after.sep _ (Finmap.mem_of_lookup_eq_some look) ((rest.domain _).mpr (.inl List.mem_cons_self))
  obtain ⟨c,tree⟩ := clean.suspended.2
  obtain ⟨w',phi',a',same,_,_,ok⟩ := edit
  have eq := congrArg SiteData.handle same
  have ef := congrArg SiteData.splitterPhi same
  have eg := congrArg SiteData.storage same
  change w = w' at eq
  change phi = phi' at ef
  change a = a' at eg
  subst w' phi' a'
  exact ⟨c,(ok c tree).1⟩

end Normal
end DCH.Unified.Merger.PhysMergerFinal.Finish
