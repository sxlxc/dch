module

public import DCH.Incremental.TrackedInsert
public import DCH.Incremental.InputRows
import Mathlib.Tactic

/-! Persistent state of a geometric base heap on the pointer machine.
The logical input list and the searchable upper chain occupy disjoint
parts of the same physical heap. -/
@[expose] public section
noncomputable section
namespace DCH.Incremental.ResidentBase
open PointerMachine HeapFrame NeighborPayload
open Columns.TreeMachine (contents)
open InputRows (Cell Mem Code)
open scoped Classical

structure Chart where
  rows : List ℕ
  ids : Finset ℕ
  read : Word→Nbr
  tree : NativeTree

def Chart.credit (c : Chart) (S : Finset Point) := TrackedChain.credit (contents c.read c.tree) S.card

structure ChartAt (s : Mem) (c : Chart) (S : Finset Point) : Prop where
  index : TrackedChain.Index s.heap c.rows c.ids c.read c.tree
  geometry : Rep (contents c.read c.tree) S
  root : s.reg 0=Columns.TreeMachine.root c.tree
  head : s.reg 26=Arena.front c.rows .nil
  zero : s.reg 29=.nil

theorem ChartAt.move {s t : Mem} {c S} (old : ChartAt s c S)
    (same : ∀ i∈c.rows,t.heap.lookup i=s.heap.lookup i) (root : t.reg 0=s.reg 0)
    (head : t.reg 26=s.reg 26) (zero : t.reg 29=s.reg 29) : ChartAt t c S :=
  ⟨old.index.mono same,old.geometry,root.trans old.root,head.trans old.head,zero.trans old.zero⟩

def outside (s : Mem) (c : Chart) := TrackedChain.outside s.heap c.rows

def insertChart := TrackedChain.insertPoint.bank 7

theorem insertChart_runs {s : Mem} {c : Chart} {S} (old : ChartAt s c S) (p : Point) (fresh : p∉S)
    (x : s.reg 1=.scalar p.1) (y : s.reg 2=.scalar p.2) :
    ∃ u b k,insertChart.Runs s u k (s.size+6) ∧ ChartAt u b (insert p S) ∧
      b.rows.length≤c.rows.length+6 ∧ outside u b=outside s c ∧
      (∀i∈outside s c,u.heap.lookup i=s.heap.lookup i) ∧ (∀ i : Fin 37, 30 ≤ i.val → u.reg i=s.reg i) ∧
      k+b.credit (insert p S)≤c.credit S+TrackedChain.rate*logBudget S.card := by
  obtain ⟨v,rows,ids,read,tree,k,run,idx,rep,root,head,zero,len,foreign,frame,time⟩ :=
    TrackedChain.insert_runs (s.base (K:=7)) p old.index old.geometry fresh old.root x y old.head old.zero
  let u := v.extend (s.extra (K:=7))
  have lift := TrackedChain.insertPoint.bank_runs (s.extra (K:=7)) run
  rw [Store.extend_base] at lift
  have low (i : Fin 30) : u.reg (Fin.castAdd 7 i)=v.reg i := by simp [u,Store.extend]
  exact ⟨u,⟨rows,ids,read,tree⟩,k,lift,⟨idx,rep,(low 0).trans root,(low 26).trans head,(low 29).trans zero⟩,
    len,foreign,frame,bank_high (K:=7) s v,time⟩

structure BaseAt (s : Mem) (inputs : List Cell) (c : Chart) : Prop where
  list : InputRows.ListRep s.heap inputs
  first : s.reg 30=InputRows.front inputs
  chart : ChartAt s c (InputRows.points inputs)
  apart : Disjoint (InputRows.names inputs) c.rows.toFinset

def footprint (xs : List Cell) (c : Chart) := InputRows.names xs∪c.rows.toFinset

theorem BaseAt.live {s xs c} (rep : BaseAt s xs c) : footprint xs c⊆s.heap.keys :=
  Finset.union_subset rep.list.cells.live rep.chart.index.managed.live

def insertPoint : Routine 37 6 := .seq 29 InputRows.push insertChart

theorem insert_runs {s : Mem} {xs c} (old : BaseAt s xs c) (p : Point) (fresh : p∉InputRows.points xs)
    (x : s.reg 1=.scalar p.1) (y : s.reg 2=.scalar p.2) :
    ∃ u a b k,insertPoint.Runs s u k (s.size+7) ∧ BaseAt u (⟨a,p⟩::xs) b ∧
      b.rows.length≤c.rows.length+6 ∧ u.heap.keys\footprint (⟨a,p⟩::xs) b=s.heap.keys\footprint xs c ∧ (∀i∈s.heap.keys,i∉footprint xs c →
        u.heap.lookup i=s.heap.lookup i ∧ i∉footprint (⟨a,p⟩::xs) b) ∧
      k+b.credit (insert p (InputRows.points xs)) ≤ c.credit (InputRows.points xs)+(TrackedChain.rate+11)*logBudget (InputRows.points xs).card := by
  let a := s.heap.keys.sup Nat.succ
  let b : Mem := ⟨Function.update (Function.update s.reg 31 (.ptr a)) 30 (.ptr a),s.heap.insert a (InputRows.row p (InputRows.front xs))⟩
  obtain ⟨push,list,miss⟩ := InputRows.push_runs s p xs old.list fresh old.first x y
  change a∉s.heap.keys at miss
  have prev (i) (hi : i∈s.heap.keys) : b.heap.lookup i=s.heap.lookup i := Finmap.lookup_insert_of_ne _ (fun eq => miss (eq ▸ hi))
  have model : ChartAt b c (InputRows.points xs) := old.chart.move (fun i hi => prev i (old.chart.index.managed.live (List.mem_toFinset.mpr hi))) rfl rfl rfl
  obtain ⟨u,d,k,run,chart,len,eq,frame,ports,time⟩ := insertChart_runs model p fresh x y
  have apart : Disjoint (InputRows.names (⟨a,p⟩::xs)) c.rows.toFinset := by
    rw [InputRows.names_cons,Finset.disjoint_insert_left]
    exact ⟨fun hi => miss (old.chart.index.managed.live hi),old.apart⟩
  have protected_ (i) (hi : i∈InputRows.names (⟨a,p⟩::xs)) : i∈outside b c :=
    Finset.mem_sdiff.mpr ⟨list.cells.live hi,Finset.disjoint_left.mp apart hi⟩
  have off {i} (hi : i∈outside b c) : i∉d.rows.toFinset := (Finset.mem_sdiff.mp (show i∈outside u d from eq ▸ hi)).2
  have next := list.mono (fun i hi => frame i (protected_ i hi))
  have actual := Routine.seq_runs 29 push run
  have cap : b.size≤s.size+1 := push.output_size
  refine ⟨u,a,d,10+1+k,actual.mono le_rfl (by omega),⟨next,(ports 30 (by decide)).trans (by simp [b,InputRows.front]),
    by simpa only [InputRows.points_cons] using chart,Finset.disjoint_left.mpr (fun i hi => off (protected_ i hi))⟩,
    len,?_,?_,?_⟩
  · have keys : b.heap.keys=insert a s.heap.keys := by ext;simp [b,Finmap.mem_keys]
    have part := eq
    change u.heap.keys\d.rows.toFinset=b.heap.keys\c.rows.toFinset at part
    rw [keys] at part
    ext i
    have local_ := Finset.ext_iff.mp part i
    simp only [Finset.mem_sdiff,footprint,Finset.mem_union,InputRows.names_cons,Finset.mem_insert] at *
    grind
  · intro i live outside_
    have old_ : i∉InputRows.names xs ∧ i∉c.rows.toFinset := by simpa [footprint,not_or] using outside_
    have framing : i∈outside b c := Finset.mem_sdiff.mpr ⟨Finmap.mem_keys.mpr (Finmap.mem_insert.mpr (.inr (Finmap.mem_keys.mp live))), old_.2⟩
    have gone : i≠a := fun eq => miss (eq ▸ live)
    refine ⟨(frame i framing).trans (prev i live),?_⟩
    simp only [footprint,InputRows.names_cons,Finset.mem_union,Finset.mem_insert]
    exact fun hh => hh.elim (fun hin => hin.elim gone old_.1) (off framing)
  · have pos : 1≤logBudget (InputRows.points xs).card := Nat.le_add_right 1 _
    nlinarith only [time,Nat.mul_le_mul_left 11 pos]

end DCH.Incremental.ResidentBase
