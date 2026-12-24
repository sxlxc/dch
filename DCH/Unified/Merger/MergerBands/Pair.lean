module

public import DCH.Unified.Merger.MergerBands.Direction
public import DCH.Unified.Merger.MergerBands.Installed
import all DCH.Unified.Merger.SymbolicCreate
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.MergerBands
open PointerMachine HeapFrame DCH.Merger DCH.Merger.Physical DCH.Unified.JoinDelete
open DCH.JoinDelete.Physical (Directory)
open CertRefine PerturbCmp Filter
open FingerTree24Mut (Step)
open scoped Classical

open SymbolicCreate PerturbBridge

theorem Gaps.Entries.mono {h f : Rows 10} {p q : Word} {xs : List Gaps.Exit}
    (a : Gaps.Entries h p xs q) (inc : HeapSub h f) : Gaps.Entries f p xs q := by
  induction a with
  | nil => exact .nil _
  | cons lk a b p q _ ih => exact .cons (inc _ _ lk) a b (p.mono inc) (q.mono inc) ih

theorem Gaps.Records.mono {h f : Rows 10} {p : Word} {bs : List Gaps.Band}
    (a : Gaps.Records h p bs) (inc : HeapSub h f) : Gaps.Records f p bs := by
  induction a with
  | nil => exact .nil
  | snoc lk l r x y entries _ ih =>
    exact .snoc (inc _ _ lk) l r (x.mono inc) (y.mono inc) (entries.mono inc) ih

theorem Renew.Cursor.mono {h f : Rows 10} {p : Word} {V : List TaggedPoint}
    (a : Renew.Cursor h p V) (inc : HeapSub h f) : Renew.Cursor f p V := by
  obtain ⟨xs,path,pts,eq⟩ := a.points
  refine ⟨xs,path.mono ?_,fun x m => (pts x m).mono inc,eq⟩
  intro i m
  obtain ⟨_,lk⟩ := Finmap.mem_iff.mp (Finmap.mem_keys.mp (path.mem_keys _ m))
  exact (inc _ _ lk).trans lk.symm

namespace Init
open Renew

structure Ports where
  v : Port
  m : Port
  b : Port
  d : Fin CreateRegs → Word

def Ports.regs (p : Ports) (h : Rows 10) := (args p.v p.m p.b p.d h).reg

structure Input (p : Ports) (h : Rows 10) (pool : Finset Point) (V : List TaggedPoint)
    (bs : List Gaps.Band) : Prop where
  cursor : Cursor h (p.v 0) V
  records : Gaps.Records h (p.b 0) bs
  points : ∀ x ∈ V, x ∈ activePool pool
  cols : ∀ g ∈ bs.flatMap Gaps.Band.gaps, ∀ x ∈ g.points, x ∈ activePool pool

def batch (V : List TaggedPoint) (bs : List Gaps.Band) := initial V (bs.flatMap Gaps.Band.gaps)

def pair : Routine (Regs+Regs) 10 := Banks.join direction direction 0

def stop (x y z : Mem) (t : Machine) := (args x.reg y.reg z.reg t.reg t.heap).reg

theorem pair_runs {h : Rows 10} {p q : Ports} {pool : Finset Point}
    {V W : List TaggedPoint} {bs cs : List Gaps.Band}
    (a : Input p h pool V bs) (b : Input q h pool W cs) :
    let n := (batch V bs).size + (batch W cs).size
    ∃ (x y z x' y' z' : Mem) (t u : Machine) (l r : Rows 10),
      pair.Runs (Banks.store (p.regs h) (q.regs h) h)
        (Banks.store (stop x y z t) (stop x' y' z' u) u.heap)
        ((n+2)*localRate+9) (h.keys.card+4*n) ∧
      Installed t (batch V bs) h ∅ l ∧ Installed u (batch W cs) t.heap ∅ r ∧
      u.heap = r ∪ l ∪ h ∧ r.Disjoint l ∧ (r ∪ l).Disjoint h ∧
      (r ∪ l).keys.card ≤ n ∧ Seed.Contains t.heap u.heap ∧
      (∀ᶠ t in levels, Certifies V bs t ∧ Certifies W cs t) := by
  obtain ⟨x,y,z,t,l,one,saved,ok⟩ := direction_runs (m:=p.m) (d:=p.d) a.cursor a.records a.points a.cols
  have inc : HeapSub h t.heap := by rw [saved.heap];exact heapSub_union_right saved.sep
  obtain ⟨x',y',z',u,r,two,more,good⟩ := direction_runs (m:=q.m) (d:=q.d)
    (b.cursor.mono inc) (b.records.mono inc) b.points b.cols
  have run := Banks.runs (b:=q.regs h) 0 one two
  have eq : t.heap = l ∪ h := by simpa using saved.heap
  have eq' : u.heap = r ∪ t.heap := by simpa using more.heap
  have sep : r.Disjoint t.heap := (rows_disjoint_union_left.mp more.sep).2
  have contain : Seed.Contains t.heap u.heap := by rw [eq'];exact fun _ _ => under sep
  rw [eq,rows_disjoint_union_right] at sep
  have le : t.heap.keys.card ≤ h.keys.card + 4*(batch V bs).size := one.output_size
  obtain ⟨_,_,_,_,left,_⟩ := saved.shortcuts
  obtain ⟨_,_,_,_,right,_⟩ := more.shortcuts
  refine ⟨x,y,z,x',y',z',t,u,l,r,run.mono ?_ ?_,saved,more,?_,sep.1,
    rows_disjoint_union_left.mpr ⟨sep.2,(rows_disjoint_union_left.mp saved.sep).2⟩,?_,
    contain,ok.and good⟩
  · simp only [batch,Nat.add_mul];omega
  · unfold batch at le ⊢;omega
  · rw [eq',eq,rows_union_assoc]
  rw [rows_union_card sep.1]
  simp only [batch,Renew.Window.size]
  omega

end Init
end DCH.Unified.Merger.MergerBands
