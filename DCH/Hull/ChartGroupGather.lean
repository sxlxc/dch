module

public import DCH.Hull.ChartGroupInput
import Mathlib.Tactic

/-! The input walk reads the old slots before recycling can change
their links. One cell holds the three roots from each visit. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Group
open PointerMachine HeapFrame Parametric Kinetic
open Merger.Physical.BridgeCode (Script Atom ops assign load)
open scoped Classical

open Arena (front)
open Kinetic.Tournament
variable {j h : ℕ} {m k z frame : Rows 6} {a b c : ℕ} {ids js : List ℕ}

variable {xs ys zs : List Cell} {x y : Cell} {s t : Mem} {u : Item}

variable {d : Slot.Table h} {xs' : List (Route h)} {r : Route h}
  {p : Slot.Payload} {roots : Route h → Slot.Payload}

theorem importOne_runs (s : Mem) (q : Source s a d (r::xs')) (buf : Buffer frame s.heap xs a)
    (chain : Slot.Chain d.addr frame (r::xs')) (get : p.present frame (d.addr r)) :
    ∃t b,importOne.Runs s t 24 (s.size+1) ∧
      Buffer frame t.heap (xs++[⟨a,.leaf p⟩]) b ∧
      t.reg 8=s.reg 8 ∧ Source t b d xs' := by
  obtain ⟨⟨row,rd,link⟩,_⟩ := chain
  obtain ⟨v,hit,rfl⟩ := get
  cases Option.some.inj (hit.symm.trans rd)
  let w := Slot.first d.addr xs'
  let t := ((((s.put 4 (row 2)).put 5 (row 3)).put 6 (row 4)).put 7 w).put 9 (Slot.Batch.bit w .nil)
  have stored := (buf.keep _ (Finmap.mem_of_lookup_eq_some hit)).trans hit
  have here : s.reg 7=.ptr (d.addr r) := q.here
  have ev : grab.exec s=some t := by
    by_cases eq : Slot.first d.addr xs'=.nil <;>
      simp [grab,more,ops,assign,Script.exec,Atom.exec,Assignment.eval,Comparison.target,
        Store.put,t,w,here,stored,link,q.zero,Slot.Batch.bit,eq]
  obtain ⟨run,ok⟩ := enqueue_leaf t buf q.end_ (Slot.Payload.atRow row) rfl rfl rfl
  exact ⟨added t a (.leaf (Slot.Payload.atRow row)),nextId t,
    (Routine.seq_runs 11 (grab.sound 11 ev).1 run).mono le_rfl (max_le (Nat.le_succ _) le_rfl),
    ok,rfl,rfl,rfl,rfl,q.zero⟩

theorem importAll_runs (s : Mem) (q : Source s a d xs') (buf : Buffer frame s.heap xs a)
    (chain : Slot.Chain d.addr frame xs') (get : Slot.Payload.Scattered roots d frame xs') :
    ∃t b ys,importAll.Runs s t (26*xs'.length+1) (s.size+xs'.length) ∧
      Buffer frame t.heap (xs++ys) b ∧ t.reg 8=s.reg 8 ∧ t.reg 2=.ptr b ∧
      t.reg 11=.nil ∧ ys.map Cell.value=xs'.map (fun r => Item.leaf (roots r)) := by
  induction xs' generalizing a xs s with
  | nil =>
    exact ⟨s,a,[],Routine.while_done q.stop,by simpa using buf,rfl,q.end_,q.zero,rfl⟩
  | cons r rs ih =>
    obtain ⟨u,b,run,next,reg,cur⟩ := importOne_runs s q buf chain (get r (.head _))
    obtain ⟨t,c,ys,loop,out,kept,tail,zero,data⟩ :=
      ih u cur next chain.2 (fun _ mem => get _ (.tail _ mem))
    have both := Routine.while_step (reg:=11) q.continue_ run loop
    rw [List.append_assoc,List.singleton_append] at out
    refine ⟨t,c,_,both.mono ?_ ?_,out,kept.trans reg,tail,zero,?_⟩
    · rw [List.length_cons];omega
    · have := run.output_size;rw [List.length_cons];omega
    · rw [List.map_cons,List.map_cons,data]

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Group
