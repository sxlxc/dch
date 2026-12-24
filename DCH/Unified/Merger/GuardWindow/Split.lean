module

public import DCH.Unified.Merger.GuardWindow.Partition
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.GuardWindow
open PointerMachine HeapFrame DCH.Merger DCH.Merger.Physical DCH.Unified.JoinDelete
open DCH.JoinDelete.Physical (Directory)
open MergerReplace CertRefine PerturbCmp Filter PhysMergerImpl MergerBands
open FingerTree24Mut (Step)
open scoped Classical

namespace Cut
open SymbolicApply
variable {s : Mem} {xs : Entries} {z w : Word} {bs : List Boundary} {h : Rows 10}

theorem preserveRows (rows : PatchListRows h w xs) {i : ℕ} (ne : i ∉ xs.map Prod.fst)
    (r : CertRefine.Row) : PatchListRows (h.insert i r) w xs := by
  induction xs generalizing w with
  | nil => cases w <;> exact rows
  | cons a xs ih =>
    cases w with
    | nil | scalar => contradiction
    | ptr j =>
      obtain ⟨rfl,v,lk,c,d,t,n,tail,nd⟩ := rows
      simp only [List.map_cons,List.mem_cons,not_or] at ne
      exact ⟨rfl,v,(Finmap.lookup_insert_of_ne _ (Ne.symm ne.1)).trans lk,c,d,t,n,ih tail ne.2,nd⟩

theorem partition_runs (rows : PatchListRows s.heap (patchNextWord xs) xs)
    (path : Path s.heap z bs) (nd : (bs.map Boundary.addr).Nodup)
    (dis : List.Disjoint (bs.map Boundary.addr) (xs.map Prod.fst))
    (cur : s.reg 0 = patchNextWord xs) (site : s.reg 1 = first z bs)
    (endp : s.reg 3 = z) (nil : s.reg 8 = .nil) :
    ∃ t, partition.Runs s t (7*xs.length+22*bs.length+1) s.size ∧
      t.heap = populate s.heap xs bs ∧ t.reg 0 = patchNextWord (remaining xs bs) ∧
      t.reg 1 = z := by
  induction bs generalizing s xs with
  | nil =>
    exact ⟨s,(whileNeq_done (site.trans endp.symm)).mono (by omega) le_rfl,rfl,cur,site⟩
  | cons b bs ih =>
    obtain ⟨lk,bound,next,ne,tail⟩ := path
    obtain ⟨away,unique⟩ := List.nodup_cons.mp nd
    have neq : s.reg 1 ≠ s.reg 3 := by rw [site,endp];exact ne
    obtain ⟨u,run,heap,out,addr,stop,empty,roof⟩ :=
      cut_runs (b:=b) rows cur nil site rfl lk bound
    have dec : width b.x xs + (rest b.x xs).length = xs.length := by
      unfold width rest;rw [← List.length_append,List.takeWhile_append_dropWhile]
    have sub : (rest b.x xs).map Prod.fst ⊆ xs.map Prod.fst :=
      List.map_subset _ (List.dropWhile_subset ..)
    have kept : PatchListRows u.heap (patchNextWord (rest b.x xs)) (rest b.x xs) := by
      rw [heap]; exact preserveRows roof (fun m => dis List.mem_cons_self (sub m)) _
    obtain ⟨t,go,eq,result,last⟩ := ih kept (by rw [heap];exact tail.change away _) unique
      (fun _ m n => dis (.tail _ m) (sub n)) out (addr.trans next) (stop.trans endp) empty
    have le := run.output_size
    exact ⟨t,(whileNeq_step neq run go).mono (by rw [List.length_cons];omega) (by omega),
      by rw [eq,heap,populate],result,last⟩

theorem populate_outside {i : ℕ} (ne : i ∉ bs.map Boundary.addr) :
    (populate h xs bs).lookup i = h.lookup i := by
  induction bs generalizing xs h with
  | nil => rfl
  | cons b bs ih =>
    simp only [List.map_cons,List.mem_cons,not_or] at ne
    rw [populate,ih ne.2,Finmap.lookup_insert_of_ne _ ne.1]

def Worklist (h : Rows 10) (xs : Entries) : List Boundary → Prop
  | [] => True
  | b::bs => h.lookup b.addr = some (fill b xs) ∧ Worklist h (rest b.x xs) bs

theorem populated (path : Path h z bs) (nd : (bs.map Boundary.addr).Nodup) :
    Worklist (populate h xs bs) xs bs ∧ (populate h xs bs).keys = h.keys := by
  induction bs generalizing xs h with
  | nil => exact ⟨trivial,rfl⟩
  | cons b bs ih =>
    obtain ⟨away,unique⟩ := List.nodup_cons.mp nd
    obtain ⟨tail,keys⟩ := ih (xs:=rest b.x xs)
      (path.2.2.2.2.change away (fill b xs)) unique
    rw [populate,Worklist,populate_outside away,Finmap.lookup_insert,keys,keys_insert_eq,
      Finset.insert_eq_of_mem (Finmap.mem_of_lookup_eq_some path.1)]
    exact ⟨⟨rfl,tail⟩,rfl⟩

theorem preserved (b : Boundary) (xs : Entries) (i : Fin 10) (lo : i ≠ 6) (hi : i ≠ 7) :
    fill b xs i = b.row i := by simp [fill,lo,hi]

end Cut

end DCH.Unified.Merger.GuardWindow
