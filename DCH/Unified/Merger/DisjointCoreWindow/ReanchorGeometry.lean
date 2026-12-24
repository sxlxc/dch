module
public import DCH.Unified.Merger.DisjointCoreWindow.ReanchorRows
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreWindow
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront PerturbCmp
open TieBookWrapper (Heap Row Split Name volume)
open scoped Classical

open ArchivePath
namespace Reanchor

open FingerTree24Mut (Step)

open Overlay

variable {S V T U : Finset Point} {K H : Finset Shortcut} {τ : Params} {high : Bool}
  {e : SiteEnd S V K} {b : BoundRec} {v : Loc} {l old : Line}

/-- For a surviving selection the source edge is unchanged. Only its
intersection with the new facing edge needs to be recomputed. -/
def Contact (τ : Params) (high : Bool) (b : BoundRec) (v : Loc) (old l : Line)
    {e : SiteEnd S V K} (u : Updated T U H e) : Prop :=
  match u with
  | .selected _ (.retains c _) =>
    v = b.vertex ∧ l.a = old.a ∧ l.b = old.b ∧ l.exitAt τ (if high then c.left else c.right)
  | .equality e z _ =>
    v.eval τ = (if high then z.l else z.r) ∧ Adjacent (upperVertices T) (l.a.eval τ) (l.b.eval τ) ∧
      e.point ∈ segment ℝ (l.a.eval τ) (l.b.eval τ)
  | .lost .. | .selected _ (.inverted _) => True

def Aligned (τ : Params) (high : Bool) (b : BoundRec) {e : SiteEnd S V K}
    (u : Updated T U H e) : Prop :=
  match u.current with
  | .fixed p => b.matches τ high p
  | .inverted .. => b.kind = .inverted ∧ b.line.isSome

theorem changed {u : Updated T U H e} {lost : Bool}
    (prev : b.matches τ high e) (line : b.line = some old)
    (hit : Contact τ high b v old l u) (test : u.current.inversions = lost.toNat) :
    Aligned τ high (revised b lost v l) u := by
  cases u with
  | lost =>
    have h : lost = true := by cases lost <;> first | rfl | contradiction
    subst lost;exact ⟨rfl,rfl⟩
  | equality p q same =>
    have h : lost = false := by cases lost <;> first | rfl | contradiction
    subst lost
    obtain ⟨kind,_⟩ := prev
    obtain ⟨vertex,adj,along⟩ := hit
    exact ⟨kind,vertex,l,rfl,adj,same.symm ▸ along⟩
  | selected p f =>
    cases f with
    | inverted =>
      have h : lost = true := by cases lost <;> first | rfl | contradiction
      subst lost;exact ⟨rfl,rfl⟩
    | retains c same =>
      have h : lost = false := by cases lost <;> first | rfl | contradiction
      subst lost
      obtain ⟨kind,vertex,k,mk,adj,at_,_⟩ := prev
      have eq : k = old := Option.some.inj (mk.symm.trans line)
      subst k
      obtain ⟨rfl,left,right,exit⟩ := hit
      exact ⟨kind,vertex.trans same,l,rfl,by rw [left,right];exact adj,
        by rw [left,right];exact at_.trans same,exit⟩

theorem no_awaiting {u : Updated T U H e} (ok : Aligned τ high b u) : b.kind ≠ .awaiting := by
  unfold Aligned at ok
  split at ok
  next p _ =>
    cases p <;> simp [BoundRec.matches] at ok <;> simp [ok.1]
  simp [ok.1]

end Reanchor
end DCH.Unified.Merger.DisjointCoreWindow
