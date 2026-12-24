module

public import DCH.Merger.Machine.ScanPivotDynamicStorage
import Mathlib.Tactic

/-! Both orientations retain the same physical trees through the actual archive exchange. Count every live tree and saved finger against archive volume, including never-visited cells and the fresh suffix of joined gaps. -/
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

open Exchange ArchiveSpace
variable {table : CandidateTable S} {other : CandidateTable T} {K : Finset Shortcut}
  {rs : List (Exchange.Record table T G)} {book : List Descriptor} {paid : ℕ}

inductive Present (heap : Storage) (xs : List ℕ) (record : Exchange.Record table T G) :
    Descriptor → ℕ → Prop
  | suspended {d k} (ok : Ready heap xs record.handle.active.saved d k) : Present heap xs record d k
  | boundary {d k} (eq : (signal record.lo).crossing=true ∨ (signal record.hi).crossing=true)
      (ok : Ready heap xs (.fresh record.handle.active.saved.rows) d k) : Present heap xs record d k

inductive Installed (heap : Storage) (loc : Point → ℕ) (table : CandidateTable S) :
    List (Exchange.Record table T G) → List Descriptor → ℕ → Prop
  | nil : Installed heap loc table [] [] 0
  | cons {x : Exchange.Record table T G} {xs d k ys ds m}
      (win : Window heap loc x.handle.active.saved.rows xs)
      (ready : Present heap xs x d k)
      (tail : Installed heap loc table ys ds m) :
      Installed heap loc table (x::ys) (d::ds) (k+m)

theorem Installed.swap (old : Installed heap loc table rs book paid) :
    Installed heap loc table (rs.map Exchange.Record.active) book paid := by
  induction old with
  | nil => exact .nil
  | cons win ready _ ih =>
    refine .cons win ?_ ih
    cases ready with
    | suspended ok => exact .suspended ok
    | boundary eq ok => exact .boundary eq ok

theorem exchanged {v y : SiteEnd T S K} {a b : SiteEnd S T G}
    {s : Sites table a b} {r : Opposite (K:=K) other s.bands}
    {t : Sites other v y} {u : Opposite (K:=G) table t.bands}
    {book' : List Descriptor} {paid' : ℕ} (switch : Swapped s r t u)
    (front : Installed heap loc table (inside s) book paid)
    (back : Installed heap loc other (outside r) book' paid') :
    Installed heap loc other (inside t) book' paid' ∧
    Installed heap loc table (outside u) book paid := by
  rw [switch.forward,switch.reverse]
  exact ⟨back.swap,front⟩

def units (rs : List (Exchange.Record table T G)) :=
  (rs.map (fun x => 1+heldRows x.handle)).sum

private theorem saved (a : Archived table p q) : storedRows a.cell=a.saved.rows.size := by
  cases p <;> cases q <;> rfl

private theorem row_size (c : HeldCell table p q) : heldRows c=c.active.saved.rows.size := by
  cases c with
  | payload arc => exact saved arc
  | joined => rfl

theorem Installed.bounds (old : Installed heap loc table rs book paid) :
    (book.map cells).sum≤24*units rs ∧ paid≤60000*units rs := by
  induction old with
  | nil => simp [units]
  | @cons x xs d k ys ds m win ready _ ih =>
    simp only [units,List.map_cons,List.sum_cons,row_size] at ih ⊢
    cases ready with
    | suspended ok =>
      have := storage win ok
      omega
    | boundary eq ok =>
      have limits : cells d ≤ 24*(1+x.handle.active.saved.rows.size) ∧ k≤60000*(1+x.handle.active.saved.rows.size) :=
        storage (s:=.fresh x.handle.active.saved.rows) win ok
      omega

theorem held_count (s : HeldSites table p q) : units (Exchange.stored s)=heldVolume s := by
  induction s with
  | done => rfl
  | step _ _ ih => rw [Exchange.stored,heldVolume,←ih];rfl

theorem inside_count (s : Sites table p q) :
    units (inside s)≤s.records.length+forwardRows s := by
  induction s with
  | done => exact le_rfl
  | step c _ ih =>
    cases c <;> simp only [units,inside,List.map_cons,List.sum_cons,Sites.records,List.length_cons,
      forwardRows,rows,heldRows] at ih ⊢ <;> omega

theorem outside_count {bs : List (SiteBand S T G)} (r : Opposite (K:=K) other bs) :
    units (outside r)=(r.blocks.map fun z => heldVolume z.cells).sum := by
  induction r with
  | done => rfl
  | forward _ _ _ ih => exact ih
  | reverse _ _ _ _ _ _ cells_ _ ih =>
    rw [outside,Opposite.blocks,List.map_cons,List.sum_cons]
    have count := held_count cells_
    simp only [units,List.map_append,List.sum_append] at ih count ⊢
    rw [ih,count]

theorem space {I : Inputs} {d : Bool} {X : Finset Point} {w : Model I d X}
    {book' : List Descriptor} {paid' : ℕ} (ok : w.Valid)
    (front : Installed w.source.heap w.loc w.table (inside w.arc.main) book paid)
    (back : Installed w.source.heap w.loc w.other (outside w.arc.rev) book' paid') :
    (book.map cells).sum+(book'.map cells).sum≤24*w.size ∧ paid+paid'≤60000*w.size ∧
      w.size+(book.map cells).sum+(book'.map cells).sum≤8000*(1+I.left.length+I.right.length) := by
  have one := front.bounds
  have two := back.bounds
  have bound := inside_count w.arc.main
  rw [outside_count] at two
  have sz := (Junction.space ok).2
  unfold Model.size ArchiveSpace.volume at sz ⊢
  omega

end Ordinary

end DCH.Merger.Physical.PaperReplace.Direct.Junction
