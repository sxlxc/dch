module

public import DCH.Unified.Merger.SmallSideMerger.Scrub
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.SmallSideMerger
open PointerMachine HeapFrame DCH.Merger DCH.Merger.Physical DCH.Unified.JoinDelete
open DCH.JoinDelete.Physical (Directory)
open CertRefine
open FingerTree24Mut (Step)

namespace Scrub
open Release

variable {s : Mem} {h frame : Rows 10} {xs : List Cell} {k : Cell → ℕ} {top : Word}

def Keeps (s t : Mem) := ∀ j : Fin 16, j ≠ 10 → j ≠ 12 → j ≠ 13 → t.reg j = s.reg j

theorem loop_runs (heap : s.heap = h ∪ frame) (dis : h.Disjoint frame)
    (th : Thread h k xs) (nd : (ids k xs).Nodup)
    (ptr : s.reg 10 = head xs) (top' : s.reg 2 = top) (nil : s.reg 8 = .nil) :
    ∃ t g, loop.Runs s t (27*xs.length+1) s.size ∧ t.heap = g ∪ frame ∧
      Keeps s t ∧ g.keys = h.keys ∧
      ∀ i, g.lookup i = if i ∈ ids k xs then (h.lookup i).map (wash top i) else h.lookup i := by
  induction xs generalizing h s with
  | nil =>
    exact ⟨s,h,whileNeq_done (ptr.trans nil.symm),heap,fun _ _ _ _ => rfl,rfl,by simp [ids]⟩
  | cons c cs ih =>
    obtain ⟨⟨r,l,n,b⟩,m,tail⟩ := th
    obtain ⟨v,rd⟩ := Finmap.mem_iff.mp m
    change (c.addr :: k c :: ids k cs).Nodup at nd
    simp only [List.nodup_cons,List.mem_cons,not_or] at nd
    obtain ⟨⟨ne,x⟩,y,rest⟩ := nd
    change s.reg 10 = .ptr c.addr at ptr
    obtain ⟨u,step,hu,next,keep⟩ := visit_runs heap ptr l b rd ne top' nil
    let a := (h.insert c.addr (wash top c.addr r)).insert (k c) (wash top (k c) v)
    have keys : a.keys = h.keys := by
      unfold a
      rw [keys_insert_eq,keys_insert_eq,
        Finset.insert_eq_of_mem (show c.addr ∈ h.keys from Finmap.mem_of_lookup_eq_some l),
        Finset.insert_eq_of_mem (Finmap.mem_keys.mpr m)]
    have sep : a.Disjoint frame := by rwa [rows_disjoint_iff_keys,keys,← rows_disjoint_iff_keys]
    have same (i) (hi : i ∈ ids k cs) : a.lookup i = h.lookup i :=
      (Finmap.lookup_insert_of_ne _ (fun (e : i = k c) => y (e ▸ hi))).trans
        (Finmap.lookup_insert_of_ne _ (fun e => x (e ▸ hi)))
    obtain ⟨t,g,run,ht,keep',sz,eq⟩ := ih hu sep (tail.lift same) rest (next.trans n)
      ((keep 2 (by decide) (by decide) (by decide)).trans top')
      ((keep 8 (by decide) (by decide) (by decide)).trans nil)
    have diff : s.reg 10 ≠ s.reg 8 := by simp [ptr,nil]
    refine ⟨t,g,(whileNeq_step diff step run).mono (by rw [List.length_cons];omega)
      (by have := step.output_size;omega),ht,
      fun j p q z => (keep' j p q z).trans (keep j p q z),sz.trans keys,?_⟩
    intro i
    rw [eq]
    change (if _ then (a.lookup i).map _ else a.lookup i) =
      if i ∈ c.addr :: k c :: ids k cs then _ else _
    by_cases h1 : i = c.addr
    · subst i
      simp [x,a,Finmap.lookup_insert_of_ne _ ne,l]
    by_cases h2 : i = k c
    · subst i
      simp [y,a,rd]
    simp [a,Finmap.lookup_insert_of_ne _ h1,Finmap.lookup_insert_of_ne _ h2,h1,h2]

def pass (j : Fin 16) : CertRefine.Program := .seq 8 (rCopy j 10) loop

theorem pass_runs {j : Fin 16} (heap : s.heap = h ∪ frame) (dis : h.Disjoint frame)
    (th : Thread h k xs) (nd : (ids k xs).Nodup)
    (ptr : s.reg j = head xs) (top' : s.reg 2 = top) (nil : s.reg 8 = .nil) :
    ∃ t g, (pass j).Runs s t (27*xs.length+3) s.size ∧ t.heap = g ∪ frame ∧
      Keeps s t ∧ g.keys = h.keys ∧
      ∀ i, g.lookup i = if i ∈ ids k xs then (h.lookup i).map (wash top i) else h.lookup i := by
  let u := s.put 10 (s.reg j)
  obtain ⟨t,g,run,ht,keep,keys,eq⟩ := loop_runs (s:=u) (top:=top) heap dis th nd
    (by simp [u,Store.put,ptr]) (by simp +decide [u,Store.put,top'])
    (by simp +decide [u,Store.put,nil])
  refine ⟨t,g,(Routine.seq_runs 8 (rCopy_runs s j 10) run).mono (by omega)
    (max_le le_rfl le_rfl),ht,?_,keys,eq⟩
  intro i x y z
  rw [keep i x y z]
  simp [u,Store.put,x]

end Scrub
end DCH.Unified.Merger.SmallSideMerger
