module

public import DCH.Merger.Machine.ScanPivotNativeHostMirrorCoreDriverSpace
import Mathlib.Tactic

/-! Write each branch tag, pivot and child link once and compose the traversal costs of the child heaps. -/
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

variable {t : ℕ} {i : ℕ} {l r c : FBody} {p q : Ptr} {g : Bool} {v z : Word}

theorem end_case (h : Storage) (kind : ∀j,shape j xs b=.terminal) : Made xs h b h .nil 1 :=
  ⟨.terminal (kind h),fun j _ => .terminal (kind j)⟩

theorem jump_case (kind : ∀j,shape j xs b=.jump l) (left : Made xs h l k w n) :
    ∃o a,Made xs h b o a (n+24) := by
  obtain ⟨i,free⟩ := free_slot k
  let e := layout 0 .nil w .nil .nil .nil
  have extra := fresh_row free e
  refine ⟨_,_,.jump (kind _) left.run free,?_⟩
  intro j ex
  exact .jump (kind j) (SourceSplice.Extends.read ex (lookup_row k i e 0))
    (SourceSplice.Extends.read ex (lookup_row k i e 2)) (left.stored j (extra.trans ex))

theorem fork_case (kind : ∀j,shape j xs b=.fork g p l r) (mem : member xs p)
    (left : Made xs h l j v n) (right : Made xs j r k w m) :
    ∃o a,Made xs h b o a (n+m+24) := by
  obtain ⟨i,free⟩ := free_slot k
  let e := layout (if g then 1 else 2) (encode p) v w .nil .nil
  have extra := fresh_row free e
  refine ⟨_,_,.fork (kind _) left.run right.run free,?_⟩
  intro u ex
  have rd (f) := SourceSplice.Extends.read ex (lookup_row k i e f)
  exact .fork (kind u) mem (rd 0) (rd 1) (rd 2) (rd 3)
    (left.stored _ (right.run.keeps.trans (extra.trans ex))) (right.stored _ (extra.trans ex))

theorem tier_case (kind : ∀a,Physical.Extends h a → shape a xs b=.expand p q l c r)
    (lo : member xs p) (hi : member xs q) (left : Made xs h l j v n)
    (mid : Made xs j c u z t) (right : Made xs u r k w m) :
    ∃o a,Made xs h b o a (n+t+m+80) := by
  obtain ⟨i,free⟩ := free_slot k
  let e := layout 3 (encode p) v z (encode q) w
  have extra := fresh_row free e
  refine ⟨_,_,.expand (kind _ (Physical.Extends.refl _)) left.run mid.run right.run free,?_⟩
  intro o ex
  have rd (f) := SourceSplice.Extends.read ex (lookup_row k i e f)
  have last := extra.trans ex
  have middle := right.run.keeps.trans last
  have start := mid.run.keeps.trans middle
  exact .expand (kind _ (left.run.keeps.trans start)) lo hi (rd 0) (rd 1) (rd 4)
    (rd 2) (rd 3) (rd 5) (left.stored _ start) (mid.stored _ middle) (right.stored _ last)

end Driver

end DCH.Merger.Physical.PaperReplace.ClippedLookup.Bands
