module

public import DCH.Hull.ChartBucketReport
import Mathlib.Tactic

/-! Execute the complete installation pass. The input is a list of
reports with no resolved locations. Each chunk header and line argument
is built, consumed and reclaimed before the next report. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Buckets.Stream
open PointerMachine HeapFrame IntervalTree Parametric
open Sentinels.Symbolic.RecordKeys hiding Report
open Sentinels.Symbolic (Report)
open Batch (Edits atExtra Extras)
open Packet (chunkEdits)
open scoped Classical

variable {s : Mem} {c : Config} {epoch : Epoch} {q : Rows 6} {fb : Row} {ticket : Point→ℕ}
variable {m : Fleet} {nav : Word} {e : Extras} {N : ℕ}

/-- Source rows required for the new chunk keys. The stack itself can be temporary. -/
def Keys (c : Config) (q src : Rows 6) (fb : Row) : Word → List Report → Prop
  | _,[] => True
  | w,r::rs => ∃i row,w=.ptr i ∧ q.lookup i=some row ∧
      Packet.Keys c fb (row 2) (row 3) r src ∧ Keys c q src fb (row 0) rs

theorem loop_runs (limit : NavigationCompare.clock=N) (inj : Batch.Injective c)
    (old : Archive (atExtra c e) s.heap m epoch q fb) (stable : Stable c s.heap m epoch fb nav)
    (rs : List Report) (p : Word) (cur : Ready s c nav p) (stack : Input c q fb ticket p rs)
    (safe : Batch.Safe c epoch (schedule c epoch ticket rs)) :
    let xs := schedule c epoch ticket rs
    ∃t b e' k,loop.Runs s t k (Packet.peak c s.heap m xs) ∧ Ready t c nav .nil ∧
      Packet.Done N c q fb epoch xs s.heap t.heap m b e' k
        (searches N c epoch rs+36*xs.length+75*rs.length+1) e (fun src => Keys c q src fb p rs) := by
  induction rs generalizing s p m e epoch with
  | nil =>
    change p=.nil at stack
    subst p
    have run := Routine.while_done (reg:=high 4) (body:=body) (test_nil cur)
    have sz : s.size≤c.space s.heap m := old.index.space
    refine ⟨s,m,e,1,run.mono le_rfl (by unfold Packet.peak;omega),cur,fun _ cat _ => cat,fun _ _ => rfl,old,
      BucketMemory.Native.Transition.id old.index.joint old.index.aligned,le_rfl,?_⟩
    change 1+c.potential m epoch≤c.potential m epoch+_+1
    omega
  | cons r rs ih =>
    obtain ⟨i,row,rfl,rd,pair,arcs,tail⟩ := stack
    let x := chunkEdits c epoch ticket r
    let y := schedule c epoch ticket rs
    change Batch.Safe c epoch (x++y) at safe
    obtain ⟨first,rest⟩ := safe_split c epoch x y safe
    obtain ⟨u,f,e',i,run,next,one⟩ := report_runs limit inj old stable r cur rd pair arcs first
    have more := stable.after one.step
    have ok : Batch.Safe c (Batch.result c epoch x) (schedule c (Batch.result c epoch x) ticket rs) := by
      rw [schedule_after];exact rest
    obtain ⟨t,b,z,j,last,fin,two⟩ := ih one.archive more (row 0) next tail ok
    rw [schedule_after,searches_after] at two
    rw [schedule_after] at last
    have done := combine one two
    have calls := Routine.while_step (test_cons cur) run last
    have sz : s.size≤Packet.peak c s.heap m x := run.input_size
    have mid : u.size≤Packet.peak c u.heap f y := last.input_size
    refine ⟨t,b,z,i+2+j,calls.mono le_rfl ?_,fin,?_,done.untouched,done.archive,done.step,done.space,?_⟩
    · change _≤Packet.peak c s.heap m (x++y)
      change max (max s.size (Packet.peak c s.heap m x)) (max u.size (Packet.peak c u.heap f y))≤_
      have grow : c.space u.heap f≤c.space s.heap m+7*x.length := one.space
      unfold Packet.peak at *
      rw [List.length_append];omega
    · intro src cat keys
      obtain ⟨j,r',he,rd',hkeys,hrest⟩ := keys
      cases Word.ptr.inj he
      cases Option.some.inj (rd.symm.trans rd')
      exact done.catalog src cat ⟨hkeys,hrest⟩
    · have bill := done.paid
      simp only [searches,List.map_cons,List.sum_cons,List.length_cons,schedule,List.flatMap_cons,
        List.length_append] at bill ⊢
      omega

theorem program_runs (limit : NavigationCompare.clock=N) (inj : Batch.Injective c)
    (s : Mem) (old : Archive (atExtra c e) s.heap m epoch q fb)
    (stable : Stable c s.heap m epoch fb (s.reg (high 2))) (root : s.reg (high 1)=c.root)
    (rs : List Report) (stack : Input c q fb ticket (s.reg (high 0)) rs)
    (safe : Batch.Safe c epoch (schedule c epoch ticket rs)) :
    let xs := schedule c epoch ticket rs
    ∃t b e' k,program.Runs s t k (Packet.peak c s.heap m xs) ∧ Ready t c (s.reg (high 2)) .nil ∧
      Packet.Done N c q fb epoch xs s.heap t.heap m b e' k
        (searches N c epoch rs+36*xs.length+75*rs.length+6) e (fun src => Keys c q src fb (s.reg (high 0)) rs) := by
  obtain ⟨a,init_,same,cur⟩ := init_runs s root
  have first : Archive (atExtra c e) a.heap m epoch q fb := by rw [same];exact old
  have idx : Stable c a.heap m epoch fb (s.reg (high 2)) := by rw [same];exact stable
  obtain ⟨t,b,e,k,run,fin,done⟩ := loop_runs limit inj first idx rs _ cur stack safe
  have both := Routine.seq_runs (high 4) init_ run
  rw [same] at both
  have sz : s.size≤c.space s.heap m := old.index.space
  refine ⟨t,b,e,_,both.mono le_rfl (max_le (by unfold Packet.peak;omega) le_rfl),fin,done.catalog,done.untouched,done.archive,?_,?_,?_⟩
  · rw [←same];exact done.step
  · rw [←same];exact done.space
  · have := done.paid;omega

end DCH.Primal.Physical.ChartIndex.Buckets.Stream
