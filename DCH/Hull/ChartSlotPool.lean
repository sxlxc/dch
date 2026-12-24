module

public import DCH.Hull.ChartSlotFresh
import Mathlib.Tactic

/-! The represented free stack consists of a linked, recycled prefix
and a virtual suffix. The next pick is exactly the functional head of
that concatenation. Only a pick in the suffix creates a row. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot
open PointerMachine HeapFrame Kinetic.Tournament
open scoped Classical

variable {h : ℕ} {d e : Table h} {xs ys : List (Route h)} {r : Route h}
  {m k frame : Rows 6} {s t : Mem}

structure Pool (d : Table h) (m : Rows 6) (stack count : Word)
    (xs : List (Route h)) : Prop where
  table : d.Valid m
  count_ : Header.Count count d.next
  available : ∃rs,d.Rest rs=xs ∧ d.All rs ∧ Chain d.addr m rs ∧ stack=first d.addr rs

theorem Pool.initial (h : ℕ) (m : Rows 6) :
    Pool (.empty h) m .nil .nil (routes h) :=
  ⟨Table.empty_valid m h,Or.inl ⟨rfl,rfl⟩,[],rfl,(fun _ hit => by cases hit),trivial,rfl⟩

/-- Every allocation, including the first in a null epoch, has
one of these two exact physical results. -/
def Change (d e : Table h) (m k : Rows 6) (old new_ : Word) (r : Route h) : Prop :=
  (e=d ∧ k=m ∧ new_=old ∧ d.Known r) ∨
  ∃ i,i∉m ∧ e=d.extend r i ∧ k=m.insert i (blank d.next old) ∧ new_=.ptr i ∧ serial r=d.next

structure Issued (d : Table h) (m : Rows 6) (old : Word)
    (r : Route h) (xs : List (Route h)) (e : Table h) (k : Rows 6) (t : Mem) : Prop where
  pool : Pool e k (t.reg 0) (t.reg 1) xs
  more : d.Extends e
  known : e.Known r
  slot : t.reg 5=.ptr (e.addr r)
  number : t.reg 6=.scalar (serial r)
  shape : Change d e m k old (t.reg 2) r

theorem take_runs (s : Mem) (eq : s.heap=m ∪ frame) (away : m.Disjoint frame)
    (pool : Pool d m (s.reg 0) (s.reg 1) (r::xs)) (zero : s.reg 7=.nil) :
    ∃t k e,take.Runs s t 18 (s.size+1) ∧ t.heap=k ∪ frame ∧ k.Disjoint frame ∧
      Issued d m (s.reg 2) r xs e k t ∧ t.reg 3=s.reg 3 ∧ t.reg 4=s.reg 4 := by
  obtain ⟨valid,count,rs,recycled,all_,chain,stack⟩ := pool
  cases rs with
  | nil =>
    obtain ⟨hit,rest⟩ := issue_eq (show (routes h).drop d.next=r::xs from recycled)
    obtain ⟨run,free⟩ := issue_runs (d:=d) s stack count zero
    rw [eq,Finmap.mem_union,not_or] at free
    let i := address s
    let k := m.insert i (blank d.next (s.reg 2))
    let t := grown s d.next
    let e := d.extend r i
    have new_ : e.Valid k := valid.extend hit free.1 rfl
    have dis : k.Disjoint frame := by
      intro j hj
      rcases Finmap.mem_insert.mp hj with rfl|member
      · exact free.2
      · exact away _ member
    have union : t.heap=k ∪ frame := by
      change s.heap.insert i _=_
      rw [eq,Finmap.insert_union]
    have result : Pool e k (t.reg 0) (t.reg 1) xs :=
      ⟨new_,Or.inr rfl,[],rest,(fun _ mem => by cases mem),trivial,stack⟩
    refine ⟨t,k,e,run,union,dis,⟨result,Table.extend_old hit i,
      ?_,?_,?_,Or.inr ⟨i,free.1,rfl,rfl,rfl,hit⟩⟩,rfl,rfl⟩
    · change serial r < d.next+1
      rw [hit];exact Nat.lt_succ_self _
    · change Word.ptr i=.ptr (Function.update d.addr r i r)
      rw [Function.update_self]
    · rw [hit];rfl
  | cons a rs =>
    obtain ⟨rfl,after⟩ := List.cons.inj recycled
    have known := all_ _ List.mem_cons_self
    obtain ⟨u,run,heap,head,n,old,point,code,rs3,rs4⟩ := pop_runs s eq valid chain known stack zero
    exact ⟨u,m,d,run.mono (by decide) (Nat.le_succ _),heap.trans eq,away,
      ⟨⟨valid,n.symm ▸ count,rs,after,fun _ mem => all_ _ (.tail _ mem),chain.2,head⟩,
      .refl _,known,point,code,Or.inl ⟨rfl,rfl,old,known⟩⟩,rs3,rs4⟩

def allocate : Code := .seq 7 (splice.code 7) take

structure Retired (d : Table h) (m : Rows 6) (head tail : Word) (xs : List (Route h)) : Prop where
  all_ : d.All xs
  list : Chain d.addr m xs
  start : head=first d.addr xs
  stop : tail=last d.addr xs

structure Allocated (d : Table h) (m : Rows 6) (old : Word) (ys : List (Route h))
    (r : Route h) (xs : List (Route h)) (e : Table h) (k : Rows 6) (t : Mem) : Prop where
  head : t.reg 3=first d.addr ys
  tail : t.reg 4=last d.addr ys
  patched : ∃w,Patch m w (last d.addr ys) ∧ Issued d w old r xs e k t

/-- One call pays seven ticks for the possible tail splice, one
handoff and eighteen ticks for the worst case of fresh issuance. -/
theorem allocate_runs (s : Mem) (eq : s.heap=m ∪ frame) (away : m.Disjoint frame)
    (pool : Pool d m (s.reg 0) (s.reg 1) xs)
    (ret : Retired d m (s.reg 3) (s.reg 4) ys)
    (nd : (ys++xs).Nodup) {rest : List (Route h)} (pick : ys++xs=r::rest) :
    ∃t k e,allocate.Runs s t 26 (s.size+1) ∧ t.heap=k ∪ frame ∧ k.Disjoint frame ∧
      Allocated d m (s.reg 2) ys r rest e k t := by
  obtain ⟨valid,count,rs,order,all_,chain,stack⟩ := pool
  have known : d.All (ys++rs) := by
    intro z hz
    exact (List.mem_append.mp hz).elim (ret.all_ z) (all_ z)
  have layout : d.Rest (ys++rs)=ys++xs := by
    rw [←order,Table.Rest,Table.Rest,List.append_assoc]
  rw [←layout,Table.Rest] at nd
  obtain ⟨u,w,splice_,union,head,num,release,zero,hd,tl,change,back⟩ :=
    splice_runs s eq ret.list chain (valid.nodup known (List.nodup_append.mp nd).1)
      stack ret.start ret.stop
  have waiting : Pool d w (u.reg 0) (u.reg 1) (r::rest) :=
    ⟨change.valid valid,num.symm ▸ count,ys++rs,layout.trans pick,known,back,head⟩
  obtain ⟨t,k,e,run,heap,dis,issued,h3,h4⟩ := take_runs u union (change.disjoint away) waiting zero
  have bound := Nat.add_le_add_right splice_.output_size 1
  rw [release] at issued
  exact ⟨t,k,e,(Routine.seq_runs 7 splice_ run).mono le_rfl
    (max_le (Nat.le_succ _) bound),heap,dis,h3.trans (hd.trans ret.start),h4.trans (tl.trans ret.stop),⟨w,change,issued⟩⟩

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot
