module

public import DCH.Hull.ChartBucketSplitSweep
import Mathlib.Tactic

/-! Finalize the upward overflow log, execute the historical split
cascade, and reclaim the queue with a single six-field routine. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Buckets.Split.Log
open PointerMachine HeapFrame IntervalTree Parametric Perturb Filter BTree Kinetic
open Sentinels.Symbolic.RecordKeys hiding Event
open Sentinels.Symbolic (Leaf)
open BucketMemory.Native.Historical (Preserves)
open Merger.Physical.BridgeCode (Script Atom ops)
open Arena (front clearedRows)
open scoped Classical

abbrev width := Write.R+5+3
abbrev Wide := PointerMachine.Store (14+width) 6
abbrev WideCode := Script (14+width) 6
def low (i : Fin 14) := Fin.castAdd width i
def bank := Fin.natAddEmb (m:=width) 14
def route : WideCode := ops [.assignment (.copy (low 2) (bank (Batch.upper 0))),
  .assignment (.copy (low 2) (low 10)),.assignment (.clear (low 13))]
def routed (s : Wide) := ((s.put (bank (Batch.upper 0)) (s.reg (low 2))).put
  (low 10) (s.reg (low 2))).put (low 13) .nil
def dispatch := Routine.seq (low 13) (reverseLog.bank width) (.seq (low 13) (route.code (low 13))
    (.seq (low 13) (RegisterMap.program cascade bank) ((Arena.sweepFrom 10 4 5).bank width)))

theorem ne (i j) : bank i≠low j := by
  intro eq
  have val := congrArg Fin.val eq
  change 14+i.val=j.val at val
  omega

theorem route_runs (s : Wide) :
    (route.code (low 13)).Runs s (routed s) 6 s.size ∧
    (routed s).reg (bank (Batch.upper 0))=s.reg (low 2) ∧
    (routed s).reg (low 10)=s.reg (low 2) ∧ (routed s).reg (low 13)=.nil := by
  have init_ : route.exec s=some (routed s) := by
    simp [route,ops,Script.exec,Atom.exec,Assignment.eval,routed,Store.put,Function.update_of_ne (Ne.symm (ne _ _))]
  exact ⟨(route.sound (low 13) init_).1,by simp [routed,Store.put,Function.update_of_ne (ne _ _)],rfl,rfl⟩

variable {c : Config} {d q : Rows 6} {m : Fleet} {fb : Row} {N : ℕ}
variable {w : Word} {epoch : Epoch} {x : Leaf}

def estimate (N : ℕ) (c : Config) (epoch : Epoch) (x : Leaf) (m b : Fleet) (k : ℕ) :=
  ∀ᶠ η in PositiveLimit,∀p : Packet.Catalog c epoch η,Separated p →
    let es := (Addressed.add (degree c.exponent) (x.value c.tag η) p.state.shadow.endpoints).ret.2
    k+c.potential b (inserted c epoch x) ≤
      c.potential m epoch+25+(es.map (weight p)).sum*rate N c+37*es.length

theorem dispatch_runs (limit : NavigationCompare.clock=N) (large : 256≤c.exponent) (s : Wide)
    (x : Leaf) (logical : Packet.Current c epoch)
    (old : Archive c s.heap m (staged c epoch x) q fb)
    (ready : Stream.Stable c s.heap m (staged c epoch x) fb w)
    (kept : Retained c s.heap m d)
    (source : Raw c.page c.tag d fb (s.reg (low 0)) (s.reg (low 1)) (changed c epoch x).events)
    (links : Heads c d (changed c epoch x).events) :
    ∃t b k,dispatch.Runs s t k (c.space s.heap m+(changed c epoch x).events.length+spare c) ∧
      Returned c epoch x q fb w s.heap t.heap m b ∧ estimate N c epoch x m b k := by
  let xs := (changed c epoch x).events
  let a := s.base (R:=14) (K:=width)
  obtain ⟨u,view,ids,rev_,temp,events,len,last⟩ := reverse_runs a kept source links old.index
  let v := u.extend (s.extra (R:=14) (K:=width))
  have first := reverseLog.bank_runs (s.extra (R:=14) (K:=width)) rev_
  unfold a at first
  rw [Store.extend_base] at first
  obtain ⟨prepare,head,spine_,zero⟩ := route_runs v
  let y := routed v
  let p := RegisterMap.gather bank y
  have arg : p.reg (Batch.upper 0)=u.reg 2 := head.trans (by simp only [v,low,Store.extend,Fin.addCases_left])
  have init_ : Events c p.heap m fb (p.reg (Batch.upper 0)) xs.reverse := by
    rw [arg];exact events
  obtain ⟨z,b,k,run,done⟩ := key_runs limit large p x logical
    (LeafPage.lift_archive old temp.physical.base) (extended ready temp.physical.base) init_
  obtain ⟨spine,post⟩ := on_return (s:=p) old ready temp done
  have call := RegisterMap.runs cascade bank y.reg run
  unfold p at call
  rw [RegisterMap.store_gather] at call
  let r := RegisterMap.store bank y.reg z
  let f := r.base (R:=14) (K:=width)
  have saved (j) : f.reg j=y.reg (low j) := RegisterMap.outside bank y.reg z.reg (fun _ => ne _ _)
  have next_ : f.reg (Arena.head 10)=front ids .nil :=
    (saved 10).trans (spine_.trans ((by simp only [v,low,Store.extend,Fin.addCases_left] : v.reg (low 2)=u.reg 2).trans last))
  obtain ⟨out,sweep_,ret,_⟩ := Arena.sweepFrom_runs 5 f ids temp.unique spine next_ ((saved 13).trans zero)
  have sweep := (Arena.sweepFrom 10 4 5).bank_runs (r.extra (R:=14) (K:=width)) sweep_
  unfold f at sweep
  rw [Store.extend_base] at sweep
  have all_ := Routine.seq_runs (low 13) first (Routine.seq_runs (low 13) prepare
    (Routine.seq_runs (low 13) call sweep))
  let t := out.extend (r.extra (R:=14) (K:=width))
  have heap : t.heap=clearedRows z.heap ids := ret
  have credits := temp.space old.index
  have bounds : s.size≤c.space s.heap m := old.index.space
  have mid : v.size≤s.size+xs.length := rev_.output_size
  have end_ : r.size≤c.space u.heap m+spare c := run.output_size
  refine ⟨t,b,k+37*xs.length+19,all_.mono ?_ ?_,by rw [heap];exact post,?_⟩
  · unfold xs;omega
  · change max (s.size+xs.length) (max v.size (max (c.space u.heap m+spare c) r.size))≤_
    change c.space u.heap m=c.space s.heap m+ids.length at credits
    change ids.length=xs.length at len
    rw [credits,len] at end_ ⊢
    exact max_le (Nat.le_trans (Nat.add_le_add_right bounds _) (Nat.le_add_right ..))
      (max_le (mid.trans (Nat.le_trans (Nat.add_le_add_right bounds _) (Nat.le_add_right ..))) (max_le le_rfl end_))
  · filter_upwards [done.paid,projected_events large epoch x] with η paid eq
    intro cat sep
    have bill := paid cat sep
    dsimp only at bill ⊢
    rw [←eq cat] at bill ⊢
    simp only [realEvents,List.length_map] at bill ⊢
    unfold xs
    omega

end DCH.Primal.Physical.ChartIndex.Buckets.Split.Log
