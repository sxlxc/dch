module

public import DCH.Merger.Machine.ScanPivotNativeHostMirrorCoreDriverBounds
import Mathlib.Tactic

/-! A costed traversal to install the splitter nodes on an existing source segment. -/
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

/-- Allocate a row, write its six used fields, and leave the others
empty. The address is supplied by the allocator. -/
def layout (tag : ℝ) (x a b y c : Word) (f : Fin 9) : Word :=
  match f.val with
  | 0 => .scalar tag
  | 1 => x
  | 2 => a
  | 3 => b
  | 4 => y
  | 5 => c
  | _ => .nil

/-- A postorder traversal of an ordinary splitter. The test of the
constructor and return cost one at an empty body. At a jump or fork we
charge 24 steps for child and pivot reads, control, one allocation and
field writes. A tier allows 80 including two digits of size at most four
and the predecessor step from the right digit. -/
inductive Emit (xs : List ℕ) : Storage → FBody → Storage → Word → ℕ → Prop
  | terminal {b h : _} (kind : shape h xs b=.terminal) : Emit xs h b h .nil 1
  | jump {b a h k w i t : _} (kind : shape h xs b=.jump a)
      (child : Emit xs h a k w t) (free : i∉k.keys) :
      Emit xs h b (k.insert i (layout 0 .nil w .nil .nil .nil)) (.ptr i) (t+24)
  | fork {b g p l r h j k u v i s t : _} (kind : shape h xs b=.fork g p l r)
      (left : Emit xs h l j u s) (right : Emit xs j r k v t) (free : i∉k.keys) :
      Emit xs h b (k.insert i (layout (if g then 1 else 2) (encode p) u v .nil .nil))
        (.ptr i) (s+t+24)
  | expand {b p q l c r h j k o u v w i s t z : _} (kind : shape h xs b=.expand p q l c r)
      (left : Emit xs h l j u s) (center : Emit xs j c k v t) (right : Emit xs k r o w z)
      (free : i∉o.keys) :
      Emit xs h b (o.insert i (layout 3 (encode p) u v (encode q) w)) (.ptr i) (s+t+z+80)

theorem free_slot (h : Storage) : ∃i,i∉h.keys := by
  refine ⟨h.keys.sup Nat.succ,fun m => ?_⟩
  exact Nat.not_succ_le_self _ (Finset.le_sup (f:=Nat.succ) m)

theorem fresh_row {i : ℕ} (free : i∉h.keys) (e : Fin 9→Word) :
    Physical.Extends h (h.insert i e) := by
  intro j r old
  have ne : j≠i := by
    intro eq
    exact free (eq ▸ Finmap.mem_of_lookup_eq_some old)
  rw [Finmap.lookup_insert_of_ne _ ne]
  exact old

theorem lookup_row (h : Storage) (i : ℕ) (e : Fin 9→Word) (f : Fin 9) :
    read (h.insert i e) i f=some (e f) := by simp [FingerTree.Code.read]

end Driver

end DCH.Merger.Physical.PaperReplace.ClippedLookup.Bands
