module
public import DCH.Unified.Merger.TwoPhaseEngine.CellHeld
public import DCH.Unified.Merger.TwoPhaseEngine.Thread
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.TwoPhaseEngine
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open TieBookWrapper (Heap Row Split)
open PerturbCmp Overlay MergerBands CertRefine ColumnRay
open scoped Classical


namespace Second
variable {S T U : Finset Point} {H : Finset Shortcut} {W : EdgeWindows S U}
  {p q : SiteEnd S T H} {s : PayloadState S} {F : List (StoredBand S T H)}
  {es : List (PhaseEvent S T H)} {ys : List SiteData} {τ : Params}

def resume : SiteEnd S T H → Bool
  | .selected _ => true
  | .equality _ => false

def ReverseRows (ys : List SiteData) (next : Bool) :=
  ∀ tail, Follows next tail → Follows true (ys.map (Prod.mk true) ++ tail)

/-- Every selection creates a non-switching internal endpoint. Only the
rightmost site of a reverse job switches the thread back to the other feed. -/
theorem reverse_rows (trace : CellTrace W p q s F es) (ord : p.Ordered q)
    (model : F.Forall₂ (Refine.Matches τ) ys) : ReverseRows ys (resume q) := by
  induction trace generalizing ys with
  | zero eq => exact (ord.1.ne eq).elim
  | pause =>
    cases model with
    | @cons z y tail rest hd tl =>
      cases tl
      obtain ⟨_,hi,_,free,_⟩ := hd
      intro more follow
      apply Follows.step free
      rename_i q _ _ _ _ _ _ _ _
      have same : switch true y = resume q := by
        cases q with
        | equality => simp [switch,resume,hi.1]
        | selected => simp [switch,resume,hi.1]
      rw [same]
      exact follow
  | select _ _ _ _ lo hi _ _ ih jh =>
    obtain ⟨l,r,rfl,left,right⟩ := Archive.split_rows model
    intro tail flow
    rw [List.map_append,List.append_assoc]
    exact ih lo left _ (jh hi right tail flow)
  | invert =>
    obtain ⟨_,_,_,_,right⟩ := Archive.split_rows model
    cases right with
    | cons bad => exact bad.elim

end Second

end DCH.Unified.Merger.TwoPhaseEngine
