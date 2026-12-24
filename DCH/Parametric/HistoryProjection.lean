module

public import DCH.Parametric.BucketProjection
public import DCH.IntervalTree.SymbolicHistory
import Mathlib.Tactic

/-! Every prefix of the ordinary comparison execution has the same
endpoint tree and residence links as its projected execution. -/

@[expose] public section
noncomputable section
namespace DCH.Parametric.Relabel
open Cslib.Algorithms.Lean IntervalTree Columns.Dictionary Maintenance BTree
open scoped Classical
variable {H : Type} {D : ℕ→ℕ} (hp : VerticalHeap H D) (e : Key ↪o Key) (d : ℕ→Point)

def mutable (e : Key ↪o Key) (s : Mutable (H×H)) : Mutable H :=
  ⟨⟨s.endpoints,buckets e s.db,s.bounds⟩,s.extents⟩

theorem empty_projects : mutable e (start (both hp e))=start hp := rfl

theorem key_projects (g : ℕ) (s : Mutable (H×H)) (x : ℝ) :
    Projects (mutable e) (insertKey hp g (point e ∘ d) (mutable e s) x) (insertKey (both hp e) g d s x) := by
  let t := Addressed.putExtent g x s.endpoints s.extents
  obtain ⟨v,tm⟩ := splits_projects hp e d s.bounds s.db t.ret.1.2
  exact ⟨congrArg (fun db => Mutable.mk ⟨t.ret.1.1,db,s.bounds⟩ t.ret.2) v,
    Nat.add_le_add_right (Nat.add_le_add_left tm t.time) 1⟩

theorem keys_projects (g : ℕ) (s : Mutable (H×H)) (xs : List ℝ) :
    Projects (mutable e) (keys hp g (point e ∘ d) (mutable e s) xs) (keys (both hp e) g d s xs) := by
  induction xs generalizing s with
  | nil => exact ⟨rfl,le_rfl⟩
  | cons x xs ih =>
    obtain ⟨v,t⟩ := key_projects hp e d g s x
    obtain ⟨v',t'⟩ := ih (insertKey (both hp e) g d s x).ret
    simp only [Projects,keys,v];exact ⟨v',Nat.add_le_add_right (Nat.add_le_add t t') 1⟩

theorem write_projects (s : Mutable (H×H)) (i : ℕ) (z : Option Target) :
    Projects (mutable e) (write hp (point e ∘ d) (mutable e s) i z) (write (both hp e) d s i z) := by
  obtain ⟨v,t⟩ := change_projects hp e d s.extents s.db i (z.map Target.placement)
  refine ⟨?_,Nat.add_le_add_right t 2⟩
  exact congrArg (fun db => Mutable.mk ⟨s.endpoints,db,fun j => if j=i then z.elim (0,0) Target.chunk else s.bounds j⟩ s.extents) v

theorem writes_projects (s : Mutable (H×H)) (xs : List Edit) :
    Projects (mutable e) (writeAll hp (point e ∘ d) (mutable e s) xs) (writeAll (both hp e) d s xs) := by
  induction xs generalizing s with
  | nil => exact ⟨rfl,le_rfl⟩
  | cons x xs ih =>
    have ⟨v,t⟩ := write_projects hp e d s x.1 x.2
    have ⟨v',t'⟩ := ih (write (both hp e) d s x.1 x.2).ret
    simp only [Projects,writeAll,v];exact ⟨v',Nat.add_le_add_right (Nat.add_le_add t t') 1⟩

theorem chunk_projects (tag : Point→ℕ) (s : Mutable (H×H)) (I : Range) (xs : List Arc) :
    Projects (mutable e) (writeChunk hp (point e ∘ d) tag (mutable e s) I xs) (writeChunk (both hp e) d tag s I xs) := by
  have home : location (mutable e s) (Sentinels.encode I.lo) (Sentinels.encode I.hi)=location s (Sentinels.encode I.lo) (Sentinels.encode I.hi) := by
    cases s.endpoints.root <;> rfl
  simp only [Projects,writeChunk,home]
  split
  · exact ⟨rfl,le_rfl⟩
  · rename_i u _
    obtain ⟨v,t⟩ := writes_projects hp e d s (blockEdits tag I u xs)
    exact ⟨v,Nat.add_le_add_right (Nat.add_le_add_left t _) 1⟩

theorem reports_projects (tag : Point→ℕ) (s : Mutable (H×H)) (xs : List Payload) :
    Projects (mutable e) (writeReports hp (point e ∘ d) tag (mutable e s) xs) (writeReports (both hp e) d tag s xs) := by
  induction xs generalizing s with
  | nil => exact ⟨rfl,le_rfl⟩
  | cons x xs ih =>
    have ⟨v,t⟩ := chunk_projects hp e d tag s x.range x.arcs
    have ⟨v',t'⟩ := ih (writeChunk (both hp e) d tag s x.range x.arcs).ret
    simp only [Projects,writeReports,v];exact ⟨v',Nat.add_le_add_right (Nat.add_le_add t t') 1⟩

theorem transaction_projects (tag : Point→ℕ) (g : ℕ) (s : Mutable (H×H)) (gone : List ℕ) (rs : List Payload) :
    Projects (mutable e) (transact hp (point e ∘ d) tag g (mutable e s) gone rs)
      (transact (both hp e) d tag g s gone rs) := by
  have ⟨v,t⟩ := keys_projects hp e d g s (endpointStream rs)
  have ⟨v',t'⟩ := writes_projects hp e d (keys (both hp e) g d s (endpointStream rs)).ret (retiredRows gone)
  have ⟨v'',t''⟩ := reports_projects hp e d tag (writeAll (both hp e) d (keys (both hp e) g d s (endpointStream rs)).ret (retiredRows gone)).ret rs
  simp only [Projects,transact,v,v'];exact ⟨v'',by omega⟩

theorem exec_projects (tag : Point→ℕ) (j : ℕ) (s : Mutable (H×H)) (c : SecondaryCall) :
    Projects (mutable e) (c.exec hp (point e ∘ d) tag j (mutable e s)) (c.exec (both hp e) d tag j s) := by
  cases c with
  | publish gone rs => exact transaction_projects hp e d tag _ s gone rs
  | erase i =>
    have ⟨v,t⟩ := bucketErase_projects hp e d s.db i
    exact ⟨congrArg (fun db => Mutable.mk ⟨s.endpoints,db,s.bounds⟩ s.extents) v,Nat.add_le_add_right t 1⟩

theorem history_projects (tag : Point→ℕ) (j : ℕ) (s : Mutable (H×H)) (cs : List SecondaryCall) :
    Projects (mutable e) (SecondaryCall.run hp (point e ∘ d) tag j (mutable e s) cs)
      (SecondaryCall.run (both hp e) d tag j s cs) := by
  induction cs generalizing s with
  | nil => exact ⟨rfl,le_rfl⟩
  | cons x xs ih =>
    obtain ⟨v,t⟩ := exec_projects hp e d tag j s x
    obtain ⟨v',t'⟩ := ih (x.exec (both hp e) d tag j s).ret
    simp only [Projects,SecondaryCall.run,v];exact ⟨v',Nat.add_le_add t t'⟩

end DCH.Parametric.Relabel
