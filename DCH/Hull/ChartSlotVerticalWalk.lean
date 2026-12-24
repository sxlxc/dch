module

public import DCH.Hull.ChartSlotVerticalDown
public import DCH.Hull.ChartSlotLive
import Mathlib.Tactic

/-! All physical vertical references are followed without a search or allocation. The path returned at the leaf includes the corresponding return pointers at every visited level. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary
open PointerMachine HeapFrame JoinDelete.Physical
open Merger.Physical.SourceSplice (setField set_keys set_read)
open scoped Classical
variable {H K J : Rows 9} {base node i j n : ℕ}

namespace Descent
open Merger.Physical.BridgeCode (Script Atom ops assign)
open Lift (Kept)

variable {s t u : Machine} {m k z frame : Rows 6} {mate : ℕ → ℕ}
  {b parent child leaf last : ℕ}

/-- The precise write sequence, including the old heap at every link. -/
inductive Written : Rows 9 → Rows 9 → ℕ → ℕ → Prop
  | stop {H : Rows 9} {i} : Written H H i 0
  | more {H K : Rows 9} {i j n}
      (link : FingerTree.Code.read H i 5=some (.ptr j))
      (tail : Written (setField H j 4 (.ptr i)) K j n) : Written H K i (n+1)

inductive Installed (H : Rows 9) (base : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → Prop
  | stop {node slot} (found : Vertical H base node slot 0) :
      Installed H base node slot 0 node slot
  | more {node slot child below depth leaf last}
      (here : Occurrence H base node slot) (top : Ancestor H node)
      (link : FingerTree.Code.read H slot 5=some (.ptr below))
      (portal : Portal H node slot child)
      (ret : FingerTree.Code.read H below 4=some (.ptr slot))
      (tail : Installed H base child below depth leaf last) :
      Installed H base node slot (depth+1) leaf last

theorem Installed.vertical (q : Installed H base node i n leaf last) : Vertical H base node i n := by
  induction q with
  | stop done => exact done
  | more occ top link port _ _ rec_ => exact .push occ top link port rec_

theorem Installed.bottom (q : Installed H base node i n leaf last) : Vertical H base leaf last 0 := by
  induction q with
  | stop done => exact done
  | more _ _ _ _ _ _ rec_ => exact rec_

theorem field_closed (closed : Lift.Closed H) (i : ℕ) (f : Fin 9) {v : Word}
    (live : Lift.Live H v) : Lift.Closed (setField H i f v) := by
  unfold setField
  split
  · exact closed
  next r hit =>
    apply closed.put
    intro j
    by_cases eq : j=f
    · rw [eq,Function.update_self];exact live
    · rw [Function.update_of_ne eq];exact closed i r hit j

set_option maxRecDepth 4096 in
theorem walk_runs (path : Vertical H base node i n)
    (ok : Ready s H mate m frame)
    (on_ : Search s H base node i) :
    ∃t k K leaf last,walk.Runs s t (15*n+1) s.size ∧ Untouched s t ∧
      Ready t K mate k frame ∧ Kept H m mate K k mate ∧ Backlinks H K n ∧
      Installed K base node i n leaf last ∧ Search t K base leaf last ∧ t.reg 3=.nil ∧
      (Lift.Closed H → Lift.Closed K) ∧ Written H K i n := by
  induction n generalizing s m H node i with
  | zero =>
    have final_ : s.reg 3=.nil := by
      cases path with
      | leaf _ _ last => exact Option.some.inj (on_.next.symm.trans last.end_)
    have stop : gate.target s=some false := by
      rw [gate,Comparison.target,on_.empty,on_.going,final_];rfl
    exact ⟨s,m,H,node,i,Routine.while_done stop,fun _ _ => rfl,ok,Kept.refl ..,Backlinks.refl H,
      .stop path,on_,final_,id,.stop⟩
  | succ n ih =>
    cases path with
    | @push node i j child _ here top link port below =>
      have go : gate.target s=some true := by
        have ptr := Option.some.inj (on_.next.symm.trans link)
        rw [gate,Comparison.target,on_.empty,on_.going,ptr];rfl
      obtain ⟨u,z,run,held,ready,current,spare⟩ := step_runs ok on_ link below
      obtain ⟨changed,back⟩ := Backlinks.return_ below i
      let tail := changed.path below
      obtain ⟨t,k,K,leaf,last,loop,same,done_,more,links,lower_,at_,nil_,closed,written⟩ := ih tail ready current
      have full := Routine.while_step (reg:=0) go run loop
      have cap := run.output_size
      have all_ := changed.compose links
      refine ⟨t,k,K,leaf,last,full.mono (by omega) (by omega),held.trans same,done_,spare.trans more,all_,
        .more (all_.occ here) (all_.top top) ((all_.same _ _ (by decide)).trans link)
          (all_.portal top port) ?_ lower_,
        at_,nil_,?_,.more link written⟩
      · rw [FingerTree.Code.read,links.unchanged tail];exact back
      · intro old
        apply closed
        apply field_closed old
        intro z eq
        obtain ⟨_,rd,_⟩ := Option.map_eq_some_iff.mp here.payload
        exact (Word.ptr.inj eq) ▸ Finmap.mem_of_lookup_eq_some rd

theorem program_runs (path : Vertical H base node i n)
    (ok : Ready s H mate m frame)
    (p : s.reg 0=.ptr base) (q : s.reg 1=.ptr node) (x : s.reg 2=.ptr i) :
    ∃t k K leaf last,program.Runs s t (15*n+11) s.size ∧ Untouched s t ∧
      Ready t K mate k frame ∧ Kept H m mate K k mate ∧ Backlinks H K n ∧
      Installed K base node i n leaf last ∧ Search t K base leaf last ∧ t.reg 3=.nil ∧
      (Lift.Closed H → Lift.Closed K) ∧ Written H K i n := by
  obtain ⟨u,init_,_,kept,ready,search⟩ := start_runs ok path p q x
  obtain ⟨t,k,K,leaf,last,run,same,done_,rest⟩ := walk_runs path ready search
  have full := Routine.seq_runs 0 init_ run
  exact ⟨t,k,K,leaf,last,full.mono (by omega) (max_le le_rfl init_.output_size),kept.trans same,done_,rest⟩

end Descent

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary
