module
public import DCH.Unified.Merger.DisjointCoreTwoPhase.Geometry
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreTwoPhase.ArchiveWindow
open DCH.Merger Historical Overlay Set
open scoped Classical

variable {S V T : Finset Point} {H D : Finset Shortcut} (w : ArchiveWindow S V T H D)

def back := w.fringe.edit.packetArray (storedColumns (UpperChain T) rfl)
def slab := w.cursor.collect w.p.point.1 w.q.point.1
def entryWork := w.slab.work + 4 * w.slab.points.length + w.view.fresh.length
def oldRight := w.prior.selections.image PointCertificate.origin
def oldBank (csp : ℕ) := w.archive.energy + w.prior.energy +
  7 * (∑ t ∈ S, (phase S V w.archive.selected t).credit csp) +
  (∑ t ∈ V, (phase V S w.oldRight t).credit csp)
def oldPotential (csp : ℕ) :=
  archivePotential S V w.archive.selected w.oldRight w.archive.energy w.prior.energy csp

def fee (csp n : ℕ) := (175 + 3*csp)*n + 11184

/-- Build both temporary arrays from the cursor and packet. The input
contains neither an assumed repair nor a proposed post-edit archive. -/
theorem complete (csp : ℕ) (large : 125 ≤ csp) :
    ∃ (arr : ColumnArray (UpperChain (discretize T H))) (limit : ℕ),
      arr.keys.size = w.slab.middle.length ∧
      (∀ x ∈ Icc w.p.point.1 w.q.point.1, arr.Valid x) ∧
      w.part.Complete w.view w.prior arr w.back (storedRows (UpperChain T) rfl)
        w.l w.r csp limit ∧
      w.entryWork + limit ≤ w.oldBank csp + fee csp w.view.fresh.length := by
  let h := w.fringe
  obtain ⟨arr,_,limit,sz,valid,_,repair,bound⟩ :=
    w.part.aligned_run h.edit h.left h.right h.first h.last h.oldGP h.oldDis h.gp h.dis
      h.cuts h.shrink h.owners h.owned h.separate h.apart h.spaced w.domains w.cursor
      (storedColumns (UpperChain T) rfl) (storedRows (UpperChain T) rfl) csp large h.rev
      _ _ h.reverseSpaced h.reverseApart h.marks h.belongs
  have cuts (k : Shortcut) (m : k ∈ H) :=
    (h.cuts k m).shrink (Subset.rfl : upperClosure S ⊆ _) h.shrink
  have out := repair.complete_archive h (by omega) (RoofSite.on_domains h.gp h.dis cuts w.domains)
  refine ⟨arr,_,sz,valid,out,?_⟩
  unfold oldBank oldRight entryWork slab fee
  rw [Nat.add_mul, Nat.add_mul]
  omega

end DCH.Unified.Merger.DisjointCoreTwoPhase.ArchiveWindow
