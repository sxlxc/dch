module

public import DCH.Hull.ChartBucketSwitch
import Mathlib.Tactic

/-! From the point at which the new endpoint keys have been inserted,
retire the old lines and install all new reports. This is one native
routine, with a common potential and a common high-water bound. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Buckets.Stream
open PointerMachine HeapFrame IntervalTree Parametric Perturb Filter
open Sentinels.Symbolic.RecordKeys hiding Report retired
open Sentinels.Symbolic (Report retired walk writeChunk powers)
open Batch (Edits atExtra Extras)
open Packet (Current)
open scoped Classical

def transaction : Prog := .seq (high 4) (Packet.retire.bank 5) program
def oldLines (s : Mem) := s.reg (pin 3)
def commands (c : Config) (epoch : Epoch) (ids : List ℕ) (ticket : Point→ℕ) (rs : List Report) :=
  retired ids++schedule c (removed c epoch ids) ticket rs

def output (c : Config) (epoch : Epoch) (ids : List ℕ) (ticket : Point→ℕ) (rs : List Report) :=
  (walk (writeChunk baseHeap.toVerticalHeap c.point (powers c.tag) ticket) (removed c epoch ids) rs).ret.data

theorem output_eq (c : Config) (epoch : Epoch) (ids : List ℕ) (ticket : Point→ℕ) (rs : List Report) :
    Batch.result c epoch (commands c epoch ids ticket rs)=output c epoch ids ticket rs := by
  rw [commands,result_append,removed,state];rfl

theorem output_transact (c : Config) (epoch : Epoch) (g : ℕ) (ids : List ℕ) (ticket : Point→ℕ)
    (rs : List Report) :
    let hp := baseHeap.toVerticalHeap
    let keys := Sentinels.Symbolic.keys hp c.point (powers c.tag) g epoch (Sentinels.Symbolic.endpoints rs)
    output c keys.ret.data ids ticket rs=
      (Sentinels.Symbolic.transact hp c.point (powers c.tag) ticket g epoch ids rs).ret.data := rfl

def maximum (c : Config) (h : Rows 6) (m : Fleet) (ids : List ℕ) (rs : List Report) :=
  c.space h m+8*(ids.length+count rs)+1+spare c
def bill (N j : ℕ) (ids : List ℕ) (rs : List Report) (failures : List ℕ) :=
  cost N j rs.length (ids.length+count rs) failures.length+49

variable {c : Config} {epoch : Epoch} {q : Rows 6} {fb : Row} {ticket : Point→ℕ}
variable {m : Fleet} {N : ℕ} {ids : List ℕ} {rs : List Report}

theorem retired_paid {h k f e i} (done : Packet.Done N c q fb epoch (retired ids) h k m f e i (36*ids.length+48)) :
    i+c.potential f (removed c epoch ids) ≤
      c.potential m epoch+ids.length*((6*Write.ordinary N+58)*logBudget c.exponent)+48 := by
  have per := Nat.mul_le_mul_left ids.length (regular N c.exponent)
  have paid := done.paid
  rw [Batch.price,Packet.retired_failures,retired,List.length_map,List.length_nil,Nat.zero_mul] at paid
  rw [Nat.mul_add ids.length _ 36,mul_comm ids.length 36] at per
  unfold removed
  rw [retired]
  omega

structure Completed (N : ℕ) (c : Config) (epoch : Epoch) (q : Rows 6) (fb : Row)
    (ids : List ℕ) (ticket : Point→ℕ) (rs : List Report) (s t : Mem) (m b : Fleet) (e : Extras) (k : ℕ) : Prop where
  catalog : ∀src, Support.Catalog c src epoch fb → Keys c q src fb (s.reg (high 0)) rs →
    Support.Catalog (atExtra c e) src (output c epoch ids ticket rs) fb
  untouched : Batch.Unchanged (commands c epoch ids ticket rs) c.extra e
  ready : Ready t c (s.reg (high 2)) .nil
  archive : Archive (atExtra c e) t.heap b (output c epoch ids ticket rs) q fb
  step : (atExtra c e).step s.heap t.heap m b (output c epoch ids ticket rs).db
  hierarchy : Stable (atExtra c e) t.heap b (output c epoch ids ticket rs) fb (t.reg (high 2))
  current : Current (atExtra c e) (output c epoch ids ticket rs)
  capacity : Capacity (atExtra c e) (output c epoch ids ticket rs)
  space : c.space t.heap b≤c.space s.heap m+7*(ids.length+count rs)
  paid : k+c.potential b (output c epoch ids ticket rs) ≤ c.potential m epoch+
    bill N c.exponent ids rs (Batch.failures c (removed c epoch ids) (schedule c (removed c epoch ids) ticket rs))

theorem Stable.relabel {h w} (a : Stable c h m epoch fb w) (e : Extras) :
    Stable (atExtra c e) h m epoch fb w := by
  obtain ⟨d,index,keep,free⟩ := a.footprint
  exact ⟨d,⟨index.hierarchy,index.links⟩,keep,free⟩

theorem transaction_runs (limit : NavigationCompare.clock=N) (large : 256≤c.exponent)
    (room : Capacity c epoch) (s : Mem) (old : Archive c s.heap m epoch q fb)
    (stable : Stable c s.heap m epoch fb (s.reg (high 2))) (root : s.reg (high 1)=c.root)
    (gone : Packet.LineStack c q (oldLines s) ids.reverse)
    (born : Input c q fb ticket (s.reg (high 0)) rs) (logical : Change c epoch ids ticket rs) :
    ∃t b e k,transaction.Runs s t k (maximum c s.heap m ids rs) ∧
      Completed N c epoch q fb ids ticket rs s t m b e k := by
  let a := s.base (K:=5)
  let mid := removed c epoch ids
  let xs := schedule c mid ticket rs
  have window := Packet.retire_publication logical.current gone
  obtain ⟨u,f,e,i,first,cut⟩ := Packet.retire_runs limit logical.current.injective a old ids gone
    (window.safe large)
  let v := u.extend (s.extra (K:=5))
  have call := Packet.retire.bank_runs (s.extra (K:=5)) first
  rw [show a=s.base (K:=5) from rfl,Store.extend_base] at call
  have keep (j) : v.reg (high j)=s.reg (high j) := by simp [v,high,Store.extend,Store.extra]
  have hierarchy : Stable c v.heap f mid fb (v.reg (high 2)) := by
    rw [keep];exact stable.after cut.step
  have patch := logical.next gone
  obtain ⟨pub,sz,inj⟩ := patch.spec born
  have room' : Capacity c mid := room.after (retired ids) c.extra
  have input : Input c q fb ticket (v.reg (high 0)) rs := by rw [keep];exact born
  obtain ⟨t,b,z,j,last,ready,done⟩ := program_runs limit inj v cut.archive hierarchy
    ((keep _).trans root) rs input (pub.safe large)
  have pair := combine cut done
  have run := Routine.seq_runs (high 4) call last
  have len : (retired ids).length=ids.length := List.length_map _
  have cost₁ := retired_paid cut
  have cost₂ := paid large room' patch done
  have fee : c.space v.heap f≤c.space s.heap m+7*(retired ids).length := cut.space
  have proof : (atExtra c z).step s.heap t.heap m b (output c epoch ids ticket rs).db := by
    rw [←output_eq];exact pair.step
  refine ⟨t,b,z,i+1+j,run.mono le_rfl ?_,?_,pair.untouched,?_,?_,proof,?_,?_,?_,?_,?_⟩
  · change max (Packet.peak c s.heap m (retired ids)) (Packet.peak c v.heap f xs)≤_
    have eq : xs.length=count rs := sz
    unfold Packet.peak maximum;omega
  · intro src cat keys
    rw [←output_eq]
    apply pair.catalog src cat
    rw [keep]
    exact ⟨trivial,keys⟩
  · rw [←keep];exact ready
  · rw [←output_eq];exact pair.archive
  · rw [ready.start,keep,←output_eq]
    exact (stable.after pair.step).relabel z
  · rw [←output_eq,commands,result_append]
    exact (reports_admissible patch born).after z
  · rw [←output_eq];exact room.after _ _
  · have lim := pair.space
    rw [List.length_append,len] at lim
    rw [←sz]
    exact lim
  · rw [←output_eq,commands,result_append]
    dsimp only [mid] at cost₂
    rw [sz] at cost₂
    unfold bill cost at *
    rw [Nat.add_mul (ids.length) (count rs)]
    change i+1+j+c.potential b (Batch.result c (removed c epoch ids)
      (schedule c (removed c epoch ids) ticket rs))≤_
    omega

end DCH.Primal.Physical.ChartIndex.Buckets.Stream
