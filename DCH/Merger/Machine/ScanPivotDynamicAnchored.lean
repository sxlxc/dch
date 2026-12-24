module

public import DCH.Merger.Machine.ScanPivotDynamicCreate
import Mathlib.Tactic

/-! The descriptor of each archive is tied to its canonical source addresses. A boundary record is always a single tree, hence can enter a join with no concatenation or auxiliary scan. -/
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

def Edge (r : Exchange.Record table T G) :=
  (signal r.lo).crossing=true ∨ (signal r.hi).crossing=true

def Single : Descriptor → Prop
  | .ordinary _ => True
  | .joined .. => False

def ExactRoot (heap : Storage) (xs : List ℕ) (r : Exchange.Record table T G)
    (d : Descriptor) (k : ℕ) :=
  Present heap (segmentOf xs r.handle.active.saved.rows) r d k ∧ (Edge r → Single d)

inductive Anchored (heap : Storage) (xs : List ℕ) (table : CandidateTable S) :
    List (Exchange.Record table T G) → List Descriptor → ℕ → Prop
  | nil : Anchored heap xs table [] [] 0
  | cons {r : Exchange.Record table T G} {d k ts ds m}
      (ready : ExactRoot heap xs r d k) (tail : Anchored heap xs table ts ds m) :
      Anchored heap xs table (r::ts) (d::ds) (k+m)

theorem Anchored.installed (src : Memory heap loc table xs)
    (h : Anchored heap xs table rs book k) : Installed heap loc table rs book k := by
  induction h with
  | nil => exact .nil
  | @cons r d k _ _ _ ready _ ih =>
    exact .cons (src.slice r.handle.active.frame.backing) ready.1 ih

theorem ExactRoot.swap {r : Exchange.Record table T G} {d : Descriptor} :
    ExactRoot heap xs r.active d k ↔ ExactRoot heap xs r d k := by
  constructor <;> rintro ⟨ready,edge⟩ <;> refine ⟨?_,edge⟩ <;> cases ready with
  | suspended h => exact .suspended h
  | boundary e h => exact .boundary e h

theorem Anchored.swap : Anchored heap xs table (rs.map Exchange.Record.active) book k ↔
    Anchored heap xs table rs book k := by
  induction rs generalizing book k with
  | nil => rfl
  | cons r tail ih =>
    rw [List.map_cons]
    constructor
    · intro old
      cases old with
      | cons front back => exact .cons (ExactRoot.swap.mp front) (ih.mp back)
    · intro old
      cases old with
      | cons front back => exact .cons (ExactRoot.swap.mpr front) (ih.mpr back)

theorem Anchored.append {more : List Descriptor} (a : Anchored heap xs table rs book k)
    (b : Anchored heap xs table ts more u) : Anchored heap xs table (rs++ts) (book++more) (k+u) := by
  induction a with
  | nil => simpa using b
  | cons front _ ih => rw [List.cons_append,List.cons_append,Nat.add_assoc];exact .cons front ih

theorem Anchored.separate (run : Anchored heap xs table (rs++ts) book k) :
    ∃l r i j,Anchored heap xs table rs l i ∧ Anchored heap xs table ts r j ∧ book=l++r ∧ k=i+j := by
  induction rs generalizing book k with
  | nil => exact ⟨_,_,_,_,.nil,run,rfl,(Nat.zero_add _).symm⟩
  | cons x ys ih =>
    rw [List.cons_append] at run
    cases run with
    | cons front tail =>
      obtain ⟨l,r,i,j,a,b,rfl,rfl⟩ := ih tail
      exact ⟨_,_,_,_,.cons front a,b,rfl,(Nat.add_assoc ..).symm⟩

theorem ExactRoot.open_tree {r : Exchange.Record table T G} {d : Descriptor}
    (held : ExactRoot heap xs r d k) (edge : Edge r) :
    ∃z,d=.ordinary z ∧ items z.tree=(segmentOf xs r.handle.active.saved.rows).map Ptr.cell ∧
      Dynamic.bank z.tree≤k := by
  have single := held.2 edge
  cases d with
  | joined => contradiction
  | ordinary z =>
    refine ⟨z,rfl,?_⟩
    cases held.1 with
    | suspended ready =>
      cases ready with
      | ordinary test loaded _ =>
        exact ⟨loaded.1,Nat.le_add_right _ _⟩
    | boundary eq ready =>
      cases ready with
      | ordinary test loaded _ =>
        exact ⟨loaded.1,Nat.le_add_right _ _⟩

end Ordinary

end DCH.Merger.Physical.PaperReplace.Direct.Junction
