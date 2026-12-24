module

public import DCH.Hull.ChartSlotBatch
import Mathlib.Tactic

/-! Verify the walk against exactly the full prefix selected by the
carry plan. Header addresses are distinct from all slot addresses. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Batch
open PointerMachine HeapFrame Kinetic Tournament
open Arena (front)
open scoped Classical

variable {h g : ℕ} {addr : Route h → ℕ} {s : Mem} {m frame : Rows 6}
  {acc : List (Route h)} {ids : List ℕ} {bs : Buckets (Route h)}

def Lists (addr : Route h → ℕ) (m : Rows 6) (bs : Buckets (Route h)) :=
  ∀ b∈bs,Chain addr m b

def Done (s : Mem) (m frame : Rows 6) (addr : Route h → ℕ)
    (rs : List (Route h)) (n : ℕ) :=
  ∃t k,walk.Runs s t (14*n+1) s.size ∧ t.heap=k ∪ frame ∧ Held s t ∧
    t.reg 3=first addr rs ∧ t.reg 4=last addr rs ∧
    Patches m k (rs.map addr) ∧ Chain addr k rs

theorem finish (eq : s.heap=m ∪ frame) (c : Cursor s addr acc ids (front ids .nil))
    (chain : Chain addr m acc) : Done s m frame addr acc 0 := by
  have test : active.target s=some false := by simpa using c.guard_
  exact ⟨s,m,Routine.while_done test,eq,⟨rfl,rfl,rfl⟩,c.head,c.tail,.refl ..,chain⟩

theorem walk_runs (big : 2≤g) (eq : s.heap=m ∪ frame)
    (tab : Blocks.Table addr m ids bs) (rows : Lists addr m bs)
    (nd : ids.Nodup) (unique : ((acc++bs.flatten).map addr).Nodup)
    (apart : List.Disjoint ids ((acc++bs.flatten).map addr))
    (chain : Chain addr m acc)
    (c : Cursor s addr acc ids (front (ids.drop (plan g bs).levels) .nil)) :
    Done s m frame addr (acc++(plan g bs).retired) (plan g bs).levels := by
  induction bs generalizing s m acc ids with
  | nil =>
    simp only [plan,List.append_nil]
    exact finish eq c chain
  | cons b bs ih =>
    cases tab with
    | @cons i _ ids _ header tab =>
      by_cases small : b.length+1<g
      · simp only [plan,ite_eq_left small,List.append_nil]
        simp only [plan,ite_eq_left small,List.drop_zero] at c
        exact finish eq c chain
      simp only [plan,ite_eq_right small,List.drop_succ_cons] at c
      simp only [List.flatten_cons,←List.append_assoc] at unique apart
      have held (j) (mem : j∈i::ids) : j∉acc.map addr := by
        intro hit
        apply apart mem
        rw [List.map_append,List.map_append]
        exact List.mem_append_left _ (List.mem_append_left _ hit)
      have nonempty : b≠[] := by intro empty;subst b;simp at small;omega
      obtain ⟨u,w,advance_,union,unchanged,cur,patch,path⟩ :=
        step s eq c header chain (rows b List.mem_cons_self) nonempty
          (held i List.mem_cons_self) (List.nodup_append.mp (List.map_append .. ▸ unique)).1
      have table : Blocks.Table addr w ids bs := tab.move
        (fun j hit => patch.outside j (fun last_ => held j (.tail _ hit) (last_mem last_)))
      have kept : Lists addr w bs := by
        intro xs mem
        apply (rows _ (.tail _ mem)).mono
        intro j hj
        apply patch.outside
        intro last_
        rw [List.map_append] at unique
        apply (List.nodup_append.mp unique).2.2 j _ j _ rfl
        · rw [List.map_append]
          exact List.mem_append_left _ (last_mem last_)
        · obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hj
          exact List.mem_map.mpr ⟨r,List.mem_flatten.mpr ⟨xs,mem,hr⟩,rfl⟩
      obtain ⟨t,k,loop,heap,same,hd,tl,patches,all_⟩ :=
        ih union table kept (List.nodup_cons.mp nd).2 unique
          (fun _ mem => apart (.tail _ mem)) path cur
      have change : Patches m w (((acc++b)++(plan g bs).retired).map addr) := by
        apply patch.batch
        intro j last_
        rw [List.map_append,List.map_append]
        exact List.mem_append_left _ (List.mem_append_left _ (last_mem last_))
      have ne : front (i::ids) .nil≠front (ids.drop (plan g bs).levels) .nil := by
        intro same_
        exact (List.nodup_cons.mp nd).1
          (List.mem_of_mem_drop (Arena.front_mem same_))
      have test : active.target s=some true := by rw [c.guard_,decide_eq_true ne]
      have run := Routine.while_step test advance_ loop
      simp only [plan,ite_eq_right small,←List.append_assoc]
      exact ⟨t,k,run.mono (by omega)
        (max_le (max_le le_rfl le_rfl) (max_le advance_.output_size advance_.output_size)),
        heap,unchanged.trans same,hd,tl,change.trans patches,all_⟩

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Batch
