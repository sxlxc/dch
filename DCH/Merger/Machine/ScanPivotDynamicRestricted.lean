module

public import DCH.Merger.Machine.ScanPivotDynamicPriorQuery
public import DCH.Merger.Machine.ScanPivotDynamicDeliver
import Mathlib.Tactic

/-! The outward anchor can itself be a previously joined descriptor after the sides changed. A paused join is retained only between two selected vertices. Every actual equality boundary remains a single tower. -/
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

variable {table : CandidateTable S} {bands bs : List (StoredBand S T G)}
  {book next : List Descriptor} {k u : ℕ} {sites : HeldSites table p q}

def AtEdge (p q : SiteEnd S T G) := (signal p).crossing=true ∨ (signal q).crossing=true

inductive Restricted (heap : Storage) (tape : List ℕ) :
    List (StoredBand S T G) → List Descriptor → ℕ → Prop
  | nil : Restricted heap tape [] [] 0
  | cons {p q s d k tail more n}
      (ready : Ready heap (segmentOf tape s.rows) s d k) (single : AtEdge p q → Single d)
      (rest : Restricted heap tape tail more n) :
      Restricted heap tape (.normal p q s::tail) (d::more) (k+n)

theorem SavedRoots.restrict (roots : SavedRoots heap xs bands book k) :
    Restricted heap xs bands book k := by
  induction roots with
  | nil => exact .nil
  | cons ready single _ ih => exact .cons ready (fun _ => single) ih

theorem Restricted.keep (kept : KeptPayloads table bands sites)
    (roots : Restricted heap xs bands book k) : Book heap xs sites book k := by
  induction kept generalizing k book with
  | nil =>
    cases roots
    exact .nil
  | cons arc _ ih =>
    cases roots with
    | cons ready single tail =>
      exact .cons ⟨.suspended ready,single⟩ (ih tail)

variable {U : Finset Point} {arr : AlignedArray (UpperChain U) p.point.1 q.point.1}
  {tape : List ℕ} {d : Descriptor} {amt : ℕ}

theorem Issued.restricted (run : Issued heap loc U p q s arr bands xs d amt book k u)
    (hit : xs=segmentOf tape s.rows) (one : AtEdge p q → Single d) :
    Restricted heap tape bands book u := by
  cases run with
  | empty => exact .nil
  | paused v call =>
    rw [hit] at call
    have single := call.single ∘ one
    cases call with
    | ordinary _ _ pause loaded =>
      exact .cons (n:=0) (.ordinary (.exits ..) loaded pause.2.2) single .nil
    | joined eq _ _ mounted => exact .cons (n:=0) (.joined eq mounted) single .nil
  | @cut p q s arr ys d m out k u v i j F H A B f a c same pos call l r =>
    have first := take_segment (xs:=tape) s.rows a.bound
    have last := drop_segment (xs:=tape) s.rows a.bound
    rw [←hit] at first last
    exact ((l.addresses first.symm trivial).append (r.addresses last.symm trivial)).restrict

end Ordinary

end DCH.Merger.Physical.PaperReplace.Direct.Junction
