module

public import DCH.Merger.Machine.ScanPivotDynamicShorten
import Mathlib.Tactic

/-! A queue of headers indexed by the observable search slots. Their endpoints may be reconstructed with new certificate witnesses, but every address and cursor still belongs to the exact source window. -/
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
variable {table : CandidateTable S} {rs : List (Exchange.Record table T G)}
  {book : List Descriptor} {k u : ℕ} {a b : List SearchSlot} {later : Storage}

inductive Queue (heap : Storage) (xs : List ℕ) (table : CandidateTable S) :
    List SearchSlot → List Descriptor → ℕ → Prop
  | nil : Queue heap xs table [] [] 0
  | cons {T : Finset Point} {G : Finset Shortcut} {r : Exchange.Record table T G}
      {d k ts ds m} (ready : ExactRoot heap xs r d k) (tail : Queue heap xs table ts ds m) :
      Queue heap xs table (Key r::ts) (d::ds) (k+m)

theorem Queue.append {more : List Descriptor} (l : Queue heap xs table a book k)
    (r : Queue heap xs table b more u) : Queue heap xs table (a++b) (book++more) (k+u) := by
  induction l with
  | nil => simpa using r
  | cons front _ ih => rw [List.cons_append,List.cons_append,Nat.add_assoc];exact .cons front ih

theorem Queue.separate (run : Queue heap xs table (a++b) book k) :
    ∃l r i j,Queue heap xs table a l i ∧ Queue heap xs table b r j ∧ book=l++r ∧ k=i+j := by
  induction a generalizing book k with
  | nil => exact ⟨_,_,_,_,.nil,run,rfl,(Nat.zero_add _).symm⟩
  | cons x ys ih =>
    rw [List.cons_append] at run
    cases run with
    | cons front tail =>
      obtain ⟨l,r,i,j,h,g,rfl,rfl⟩ := ih tail
      exact ⟨_,_,_,_,.cons front h,g,rfl,(Nat.add_assoc ..).symm⟩

theorem Anchored.queue (held : Anchored heap xs table rs book k) : Queue heap xs table (rs.map Key) book k := by
  induction held with
  | nil => exact .nil
  | cons front _ ih => exact .cons front ih

theorem Queue.install (mem : Memory later loc table xs) (held : Queue heap xs table a book k)
    (eq : a=rs.map Key) : Anchored later xs table rs book k := by
  induction held generalizing rs with
  | nil =>
    have empty : rs=[] := List.map_eq_nil_iff.mp eq.symm
    subst rs
    exact .nil
  | @cons _ _ r d k ts ds m ready _ ih =>
    cases rs with
    | nil => contradiction
    | cons x more =>
      obtain ⟨e,same⟩ := List.cons.inj eq
      obtain ⟨l,h,t,z⟩ := Key.projections (r:=r) (z_:=x) e
      exact .cons (ready.move mem (by rw [fixed_rows l h]) t z) (ih same)

theorem Queue.singleton {r : Exchange.Record table T G} (mem : Memory later loc table xs)
    (held : Queue heap xs table [Key r] book k) : ∃d,book=[d] ∧ ExactRoot later xs r d k := by
  have ok := held.install (rs:=[r]) mem rfl
  cases ok with
  | cons h t =>
    cases t
    exact ⟨_,rfl,h⟩

end Ordinary

end DCH.Merger.Physical.PaperReplace.Direct.Junction
