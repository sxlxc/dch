module

public import DCH.Hull.ChartBucketSchedule
import Mathlib.Tactic

/-! A read footprint for the historical location index is kept across
the entire stream. It may share the ordinary resident page rows. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Buckets.Stream
open PointerMachine HeapFrame IntervalTree Parametric
open Sentinels.Symbolic.RecordKeys hiding Report
open Sentinels.Symbolic (Report)
open Batch (Edits atExtra Extras)
open Packet (chunkEdits ArcStack)
open BucketMemory.Native.Historical (Preserves)
open scoped Classical

structure Stable (c : Config) (h : Rows 6) (m : Fleet) (epoch : Epoch) (fb : Row) (w : Word) : Prop where
  footprint : ∃d,Locate.Index c d epoch fb w ∧ Preserves d h ∧ ∀i∈d.keys,i∈c.pages ∨ i∉c.area m

variable {c : Config} {epoch : Epoch} {q h k : Rows 6} {fb : Row} {ticket : Point→ℕ} {m b : Fleet}
variable {w : Word} {e : Extras} {xs : Edits}

theorem Stable.index (old : Stable c h m epoch fb w) : Locate.Index c h epoch fb w := by
  obtain ⟨d,a,keep,_⟩ := old.footprint
  refine ⟨?_,?_⟩
  · have start := a.hierarchy
    cases eq : Root.named c.tag epoch.tree.root with
    | empty => rw [eq] at start;exact start
    | live n t =>
      rw [eq] at start
      obtain ⟨slot,proof⟩ := start
      refine ⟨slot,proof.mono ?_⟩
      intro i row rd
      rw [Arena.project_lookup] at rd ⊢
      obtain ⟨full,hit,rfl⟩ := Option.map_eq_some_iff.mp rd
      rw [keep _ _ hit];rfl
  · intro j hj
    obtain ⟨row,rd,back⟩ := a.links j hj
    exact ⟨row,keep _ _ rd,back⟩

theorem Stable.after (old : Stable c h m epoch fb w)
    (step : (atExtra c e).step h k m b (Batch.result c epoch xs).db) :
    Stable c k b (Batch.result c epoch xs) fb w := by
  obtain ⟨d,a,keep,free⟩ := old.footprint
  have live := Payload.kept keep
  refine ⟨d,⟨?_,?_⟩,?_,?_⟩
  · rw [Payload.tree];exact a.hierarchy
  · rw [Payload.tree];exact a.links
  · intro i row rd
    have hi := Finmap.mem_of_lookup_eq_some rd
    have eq : k.lookup i=h.lookup i := (free i hi).elim (step.pages i) (step.frame.rows i (live hi))
    exact eq.trans (keep _ _ rd)
  · exact fun i hi => (free i hi).imp_right (step.frame.free (live hi))

theorem registered (c : Config) (e : Extras) (inj : Batch.Injective c) :
    Batch.Injective (atExtra c e) := inj

theorem arcs {ls} (e : Extras) (old : ArcStack c q fb ticket w ls) :
    ArcStack (atExtra c e) q fb ticket w ls := by
  induction ls generalizing w with
  | nil => exact old
  | cons a ls ih =>
    obtain ⟨i,row,ptr,rd,line,desc,pair,rest⟩ := old
    exact ⟨i,row,ptr,rd,line,desc,pair,ih rest⟩

theorem safe_extra (e : Extras) (ok : Batch.Safe c epoch xs) :
    Batch.Safe (atExtra c e) epoch xs := by
  induction xs generalizing epoch with
  | nil => trivial
  | cons x xs ih =>
    obtain ⟨i,d⟩ := x
    obtain ⟨limit,tail⟩ := ok
    exact ⟨limit,ih tail⟩

theorem price_extra (N : ℕ) (e : Extras) (c : Config) (epoch : Epoch) (xs : Edits) :
    Batch.price N (atExtra c e) epoch xs=Batch.price N c epoch xs := by
  induction xs generalizing epoch with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨i,d⟩ := x
    rw [Batch.price_cons,Batch.price_cons,ih]
    rfl

theorem adjust {N s l z n accept} (done : Packet.Done N (atExtra c e) q fb epoch xs h k m b s l z (atExtra c e).extra accept)
    (increase : z≤n) : Packet.Done N c q fb epoch xs h k m b s l n e accept := by
  refine ⟨done.catalog,done.untouched,done.archive,done.step,done.space,?_⟩
  have paid := done.paid
  rw [price_extra] at paid
  exact paid.trans (Nat.add_le_add_left increase _)

theorem combine {N i j p r f t y z firstExtra a d}
    (first : Packet.Done N c q fb epoch xs h k m f e i p firstExtra a)
    (last : Packet.Done N c q fb (Batch.result c epoch xs) y k t f b z j r e d) :
    Packet.Done N c q fb epoch (xs++y) h t m b z (i+j) (p+r) firstExtra (fun src => a src ∧ d src) := by
  have a := first.step
  have d := last.step
  constructor
  · intro src cat args
    rw [result_append]
    exact last.catalog src (first.catalog src cat args.1) args.2
  · exact first.untouched.append last.untouched
  · rw [result_append];exact last.archive
  · rw [result_append]
    refine ⟨d.joint,d.aligned,a.frame.trans d.frame,fun j => (d.headers j).trans (a.headers j),
      fun j hj => (d.pages j hj).trans (a.pages j hj),?_,fun j hj => (d.dormant j hj).trans (a.dormant j hj),
      fun r hr => (d.descriptors r hr).trans (a.descriptors r hr)⟩
    intro j hj
    have eq := d.extents j hj
    rw [a.headers] at eq
    exact eq.trans (a.extents j hj)
  · have := first.space
    have := last.space
    rw [List.length_append];omega
  · have := first.paid
    have := last.paid
    rw [result_append,price_append];omega

end DCH.Primal.Physical.ChartIndex.Buckets.Stream
