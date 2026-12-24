module

public import DCH.Merger.Machine.ScanPivotDynamicCanonical
import Mathlib.Tactic

/-! Only two root pointers and their posted books are needed after creation. A turn of the actual model preserves these books and their credit exactly, with no linear update. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace.Direct.Junction
open PointerMachine FingerTree.Code SourceSplice SharedHandle SharedHandle.Creation BridgeCode
open OracleArray OracleArray.ProbeTree.Junction Overlay Historical
open scoped Classical

namespace Ordinary
open Dynamic
open ProbeTree.Replay

variable {S T : Finset Point} {G : Finset Shortcut} {p q : SiteEnd S T G}
  {s : PayloadState S} {heap : Storage} {loc : Point → ℕ}
  {xs : List ℕ} {f : PayloadQuery s p q} {z : Index} {spent : ℕ} {old : Ptr → Bool × Bool}

open Exchange
variable {table : CandidateTable S} {rs ts : List (Exchange.Record table T G)}
  {book : List Descriptor} {k u : ℕ}

variable {I : Inputs} {d : Bool} {X : Finset Point} {w : Model I d X}
  {v : Model I (!d) (I.side d).toFinset} {more : List Descriptor} {n m : ℕ}

def Fore (w : Model I d X) (book : List Descriptor) (k : ℕ) :=
  Anchored w.source.heap (layout w (!d)) w.table (inside w.arc.main) book k

def Rear (w : Model I d X) (book : List Descriptor) (k : ℕ) :=
  Anchored w.source.heap (layout w d) w.other (outside w.arc.rev) book k

theorem Supplied.canonical (ok : w.Valid) (s : Supplied w book u k) : Fore w book k :=
  s.run.anchored (i:=0) (j:=0) (Junction.stored ok).1
    ⟨Nat.zero_le _,by intros;omega⟩ ⟨Nat.zero_le _,by intros;omega⟩

theorem exchange (turn : Model.Turn I d w v m) :
    (Fore w book k ↔ Rear v book k) ∧ (Rear w more n ↔ Fore v more n) := by
  cases turn with
  | roots a l sw =>
    unfold Fore Rear
    change (Anchored a.source.heap (layout a (!d)) a.table (inside a.arc.main) book k ↔
      Anchored a.source.heap (layout a (!d)) a.table (outside l.rev) book k) ∧
      (Anchored a.source.heap (layout a d) a.other (outside a.arc.rev) more n ↔
      Anchored a.source.heap (layout a (!(!d))) a.other (inside l.main) more n)
    rw [Bool.not_not,sw.forward,sw.reverse,Anchored.swap]
    exact ⟨Iff.rfl,Iff.rfl⟩

theorem Created.anchored {b : Builder I d} (created : Created b book more m k n) :
    Fore b.model book k ∧ Rear b.model more n := by
  obtain ⟨_,_,_,turn,left,right,_⟩ := created.supply
  have front := left.canonical created.checked.valid
  have back := right.canonical (turn.correct created.checked.valid).1
  exact ⟨front,(exchange (book:=book) (k:=k) turn).2.mpr back⟩

theorem occupied (ok : w.Valid) (front : Fore w book k) (back : Rear w more n) :
    (book.map cells).sum+(more.map cells).sum≤24*w.size ∧ k+n≤60000*w.size ∧
      w.size+(book.map cells).sum+(more.map cells).sum≤8000*(1+I.left.length+I.right.length) :=
  space ok (Anchored.installed (Junction.stored ok).1 front)
    (Anchored.installed (Junction.stored ok).2 back)

end Ordinary

end DCH.Merger.Physical.PaperReplace.Direct.Junction
