module

public import DCH.Merger.Machine.ScanPivotNativeHostMirrorCoreDriverChildren
import Mathlib.Tactic

/-! Revalidate the stored finger from its own rows and the source interval, even when other rows of the old merger have changed. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace.ClippedLookup.Bands
open PointerMachine FingerTree.Code BridgeCode SourceSplice Overlay ApplyShortcuts SpliceView SharedHandle SharedHandle.Alignment SharedHandle.Creation
open scoped Classical

namespace Driver
open Shadow Direct.Junction

open OracleArray OracleArray.ProbeTree.Junction
variable {X : Finset Point} {sl : Slice (SiteInput X)} {loc : Point → ℕ}
variable {xs : List ℕ} {h : Storage} {a : Ptr}

open OracleArray.ProbeTree
variable {red blue : Option Point}

open Dynamic

variable {k j u : Storage} {b : FBody} {w : Word} {n m : ℕ}

variable {old : Finset ℕ}

def Frame (old : Finset ℕ) (h k : Storage) :=
  ∀i∈h.keys,i∉old → ∀f w,read h i f=some w → read k i f=some w

theorem Stored.transport (v : Stored h xs b w) (frame : Frame old h k)
    (before : Segment h xs) (after : Segment k xs)
    (tree : Private h old w) (cov : Covers xs b.rows) : Stored k xs b w := by
  induction v with
  | terminal kind => exact .terminal ((same_shape before after cov).trans kind)
  | jump kind tag child _ ih =>
    cases tree with
    | node i free live sub =>
      have c := children h cov
      rw [kind] at c
      have rd := frame _ live free
      exact .jump ((same_shape before after cov).trans kind) (rd _ _ tag) (rd _ _ child)
        (ih (sub _ (.inl rfl) _ child) c)
  | fork kind mem tag pivot left right _ _ il ir =>
    cases tree with
    | node i free live sub =>
      have c := children h cov
      rw [kind,Children] at c
      have rd := frame _ live free
      exact .fork ((same_shape before after cov).trans kind) mem (rd _ _ tag) (rd _ _ pivot)
        (rd _ _ left) (rd _ _ right) (il (sub _ (.inl rfl) _ left) c.1)
        (ir (sub _ (.inr (.inl rfl)) _ right) c.2)
  | expand kind lo hi tag low high left center right _ _ _ il ic ir =>
    cases tree with
    | node i free live sub =>
      have c := children h cov
      rw [kind,Children] at c
      have rd := frame _ live free
      exact .expand ((same_shape before after cov).trans kind) lo hi
        (rd _ _ tag) (rd _ _ low) (rd _ _ high) (rd _ _ left) (rd _ _ center)
        (rd _ _ right) (il (sub _ (.inl rfl) _ left) c.1)
        (ic (sub _ (.inr (.inl rfl)) _ center) c.2.1)
        (ir (sub _ (.inr (.inr rfl)) _ right) c.2.2)

end Driver

end DCH.Merger.Physical.PaperReplace.ClippedLookup.Bands
