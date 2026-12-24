module

public import DCH.Hull.ChartRankClear
import Mathlib.Tactic

/-! Restore the empty lower ranks in a single traversal. Reversing
their physical header addresses is valid because each now holds no block. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Blocks
open PointerMachine HeapFrame Parametric Kinetic
open Merger.Physical.BridgeCode (Script Atom ops assign load)
open scoped Classical

variable {j K : ℕ}

open Arena (front back)
open Kinetic.Tournament
variable {h g : ℕ} {addr : Route h → ℕ}
  {ids : List ℕ} {s t : Mem} {bs : Buckets (Route h)} {m k frame : Rows 6}

variable {end_ : Word} {more : List ℕ}

theorem reset_runs (s : Mem) (heap : s.heap=m ∪ frame)
    (old : Pending s ids end_ (front more .nil))
    (headers : Prefix m end_ ids) (tail : Table addr m more bs)
    (nd : (ids++more).Nodup) :
    ∃ t k,reset.Runs s t (17*ids.length+18) s.size ∧ t.heap=k ∪ frame ∧ Rewrite m k ids ∧
      Table addr k (ids.reverse++more) (List.replicate ids.length []++bs) ∧
      t.reg 7=front (ids.reverse++more) .nil ∧ t.reg 5=s.reg 5 ∧ t.reg 6=s.reg 6 := by
  induction ids generalizing s m more bs with
  | nil => exact ⟨_,m,old.finish,heap,Rewrite.refl _ _,tail,old.root,rfl,rfl⟩
  | cons a ids ih =>
    obtain ⟨⟨r,rd,link⟩,rest⟩ := headers
    obtain ⟨ev,cont,change⟩ := old.execute heap rd link
    let k := m.insert a (cleared r (front more .nil))
    let u := moved s (front ids end_) a (k ∪ frame)
    obtain ⟨miss,unique⟩ := List.nodup_cons.mp nd
    change (ids++more).Nodup at unique
    change a∉ids++more at miss
    have before : Prefix k end_ ids := rest.move
      (fun i hi => Finmap.lookup_insert_of_ne _ (fun eq => miss (eq ▸ List.mem_append_left more hi)))
    have after : Table addr k (a::more) ([]::bs) := by
      refine .cons ⟨_,Finmap.lookup_insert _,rfl,rfl,?_,rfl⟩ (tail.move ?_)
      · simp [cleared]
      · intro i hi
        exact Finmap.lookup_insert_of_ne _ (fun eq => miss (eq ▸ List.mem_append_right _ hi))
    have uniq : (ids++a::more).Nodup := by
      rw [List.nodup_append] at unique ⊢
      obtain ⟨first,second,separate⟩ := unique
      obtain ⟨left,right⟩ := not_or.mp (mt List.mem_append.mpr miss)
      refine ⟨first,List.nodup_cons.mpr ⟨right,second⟩,?_⟩
      intro i hi j hj
      rcases List.mem_cons.mp hj with rfl|m
      · exact fun eq => left (eq ▸ hi)
      exact separate i hi j m
    obtain ⟨t,g,go_,eq,same,table,root,slot,all_⟩ := ih (more:=a::more) (m:=k) u rfl cont before after uniq
    have body := resetStep.sound 0 ev
    have full := Routine.while_step old.going body.1 go_
    have sz : u.size=s.size := body.2
    have order : (a::ids).reverse++more=ids.reverse++a::more := by simp
    have buckets : List.replicate (a::ids).length ([] : List (Route h))++bs=
        List.replicate ids.length []++[]::bs := by
      rw [List.length_cons,List.replicate_succ',List.append_assoc,List.singleton_append]
    rw [order,buckets]
    refine ⟨t,g,full.mono ?_ (max_le (max_le le_rfl le_rfl) (max_le sz.le sz.le)),eq,
      change.trans same,table,root,slot,all_⟩
    change 15+2+(17*ids.length+18)≤_
    rw [List.length_cons]
    omega

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Blocks
