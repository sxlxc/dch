module

public import DCH.Merger.Machine.ScanPivotDynamicWings
public import DCH.Merger.Machine.ScanPivotDynamicRefined
import Mathlib.Tactic

/-! A successful split reuses exactly the two inclusive windows. Rebase their relative offsets in the proof so the stored trees need no address translation. -/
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

theorem take_segment (sl : Slice (SiteInput S)) {i : ℕ} (lt : i<sl.size) :
    segmentOf xs (sl.left (i+1) lt)=(segmentOf xs sl).take (i+1) := by
  rw [segmentOf,segmentOf,Slice.left,Slice.sub_size,Nat.sub_zero,List.take_take,
    Nat.min_eq_left (show i+1≤sl.size from lt)]
  rfl

theorem drop_segment (sl : Slice (SiteInput S)) {i : ℕ} (lt : i<sl.size) :
    segmentOf xs (sl.right (i+1) lt)=(segmentOf xs sl).drop i := by
  rw [segmentOf,segmentOf,Slice.right,Slice.sub_size,List.drop_take,List.drop_drop]
  simp only [Slice.sub,Nat.add_sub_cancel]

inductive SavedRoots (heap : Storage) (tape : List ℕ) :
    List (StoredBand S T G) → List Descriptor → ℕ → Prop
  | nil : SavedRoots heap tape [] [] 0
  | cons {p q s d k tail more n}
      (ready : Ready heap (segmentOf tape s.rows) s d k) (single : Single d)
      (rest : SavedRoots heap tape tail more n) :
      SavedRoots heap tape (.normal p q s::tail) (d::more) (k+n)

variable {bands bs : List (StoredBand S T G)} {more : List Descriptor}
  {sites : HeldSites table p q}

theorem SavedRoots.append (a : SavedRoots heap xs bands book k) (b : SavedRoots heap xs bs more u) :
    SavedRoots heap xs (bands++bs) (book++more) (k+u) := by
  induction a with
  | nil => simpa using b
  | cons ready single _ ih =>
    rw [List.cons_append,List.cons_append,Nat.add_assoc]
    exact .cons ready single ih

theorem SavedRoots.keep (kept : KeptPayloads table bands sites)
    (roots : SavedRoots heap xs bands book k) : Book heap xs sites book k := by
  induction kept generalizing k book with
  | nil =>
    cases roots
    exact .nil
  | cons arc _ ih =>
    cases roots with
    | cons ready single tail =>
      exact .cons ⟨.suspended ready,fun _ => single⟩ (ih tail)

variable {U : Finset Point} {arr : AlignedArray (UpperChain U) p.point.1 q.point.1}
  {tape : List ℕ} {d : Descriptor} {amt : ℕ}

theorem Issued.addresses (run : Issued heap loc U p q s arr bands xs d amt book k u)
    (hit : xs=segmentOf tape s.rows) (one : Single d) : SavedRoots heap tape bands book u := by
  induction run with
  | empty => exact .nil
  | paused v call =>
    rw [hit] at call
    cases call with
    | ordinary _ _ pause loaded =>
      exact .cons (n:=0) (.ordinary (.exits ..) loaded pause.2.2) trivial .nil
    | joined => contradiction
  | @cut p q s arr ys d m out k u v i j F H A B f a c same pos call l r ih jh =>
    have first := take_segment (xs:=tape) s.rows a.bound
    have last := drop_segment (xs:=tape) s.rows a.bound
    rw [←hit] at first last
    exact (ih first.symm trivial).append (jh last.symm trivial)

end Ordinary

end DCH.Merger.Physical.PaperReplace.Direct.Junction
