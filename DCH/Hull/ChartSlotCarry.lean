module

public import DCH.Hull.ChartSlotWalk
import Mathlib.Tactic

/-! Starting at the root and the cut returned by the rank probe,
link the full ranks, splice the recycle stack, and issue exactly
the route prescribed by the functional insertion. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot
open PointerMachine HeapFrame Kinetic Tournament
open Arena (front)
open scoped Classical

variable {h g : ℕ} {addr : Route h → ℕ} {s t : Mem} {m k frame : Rows 6}
  {xs ys zs : List (Route h)} {ids : List ℕ} {bs : Buckets (Route h)}
  {r : Route h} {d e : Table h} {old : Word}

theorem Batch.program_runs (s : Mem) (big : 2≤g) (eq : s.heap=m ∪ frame)
    (tab : Blocks.Table addr m ids bs) (rows : Batch.Lists addr m bs)
    (nd : ids.Nodup) (unique : (bs.flatten.map addr).Nodup)
    (apart : List.Disjoint ids (bs.flatten.map addr))
    (root : s.reg 5=front ids .nil)
    (stop : s.reg 6=front (ids.drop (plan g bs).levels) .nil) :
    let p := plan g bs
    ∃t k,Batch.program.Runs s t (14*p.levels+11) s.size ∧ t.heap=k ∪ frame ∧
      Batch.Held s t ∧ t.reg 3=first addr p.retired ∧ t.reg 4=last addr p.retired ∧
      Patches m k (p.retired.map addr) ∧ Chain addr k p.retired ∧ Blocks.Table addr k ids bs := by
  obtain ⟨u,start_,heap,kept,c⟩ := Batch.start s addr root stop
  obtain ⟨t,k,loop,union,held,head,tail,change,path⟩ :=
    Batch.walk_runs big (heap.trans eq) tab rows nd unique apart (acc:=[]) (by trivial) c
  refine ⟨t,k,(Routine.seq_runs 7 start_ loop).mono (by omega)
    (max_le le_rfl start_.output_size),union,kept.trans held,head,tail,change,path,?_⟩
  apply tab.move
  intro i hi
  apply change.outside
  intro bad
  apply apart hi
  rw [plan_partition g bs,List.map_append,List.map_append]
  exact List.mem_append_left _ (List.mem_append_left _ bad)

def carry : Code := .seq 7 Batch.program allocate

structure Result (d : Table h) (m : Rows 6) (old : Word) (ys : List (Route h))
    (r : Route h) (xs : List (Route h)) (e : Table h) (k : Rows 6) (t : Mem) : Prop where
  update : ∃w,Patches m w (ys.map d.addr) ∧ Allocated d w old ys r xs e k t

structure Ranked (d : Table h) (m : Rows 6) (ids : List ℕ)
    (bs : Buckets (Route h)) (free : List (Route h)) : Prop where
  header : Blocks.Table d.addr m ids bs
  rows : Batch.Lists d.addr m bs
  unique : ids.Nodup
  apart : List.Disjoint ids (bs.flatten.map d.addr)
  names : d.All bs.flatten
  distinct : (bs.flatten++free).Nodup

theorem Ranked.removed (rank : Ranked d m ids bs xs) (g : ℕ) :
    d.All (plan g bs).retired ∧ ((plan g bs).retired++xs).Nodup := by
  have all_ := rank.names
  have unique := rank.distinct
  rw [plan_partition g bs] at all_ unique
  simp only [List.append_assoc] at all_ unique
  refine ⟨fun _ mem => all_ _ (List.mem_append_left _ mem),?_⟩
  obtain ⟨nd,other,apart⟩ := List.nodup_append.mp unique
  exact List.nodup_append.mpr ⟨nd,(List.nodup_append.mp (List.nodup_append.mp other).2.1).2.1,
    fun i hi j hj => apart i hi j (List.mem_append_right _ (List.mem_append_right _ hj))⟩

/-- No counter or index arithmetic is used for the lookup. The
table and cut are pointers left by the rank traversal. -/
theorem carry_runs (s : Mem) (big : 2≤g) (eq : s.heap=m ∪ frame) (away : m.Disjoint frame)
    (pool : Pool d m (s.reg 0) (s.reg 1) xs) (rank : Ranked d m ids bs xs)
    (root : s.reg 5=front ids .nil) (stop : s.reg 6=front (ids.drop (plan g bs).levels) .nil)
    (pick : (plan g bs).retired++xs=r::zs) :
    ∃t k e,carry.Runs s t (14*(plan g bs).levels+38) (s.size+1) ∧ t.heap=k ∪ frame ∧
      k.Disjoint frame ∧ Result d m (s.reg 2) (plan g bs).retired r zs e k t := by
  have unique := pool.table.nodup rank.names (List.nodup_append.mp rank.distinct).1
  obtain ⟨u,w,link_,union,saved,head,tail,change,path,_⟩ :=
    Batch.program_runs s big eq rank.header rank.rows rank.unique unique rank.apart root stop
  obtain ⟨known,nd⟩ := rank.removed g
  have now : Pool d w (u.reg 0) (u.reg 1) xs := by
    rw [saved.1,saved.2.1]
    exact pool.patches known nd change
  obtain ⟨t,k,e,alloc,heap,dis,result⟩ :=
    allocate_runs u union (change.disjoint away) now ⟨known,path,head,tail⟩ nd pick
  rw [saved.2.2] at result
  exact ⟨t,k,e,(Routine.seq_runs 7 link_ alloc).mono (by omega) (max_le (Nat.le_succ _)
    (Nat.add_le_add_right link_.output_size _)),heap,dis,⟨w,change,result⟩⟩

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot
