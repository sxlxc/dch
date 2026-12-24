module

public import DCH.Unified.Merger.PhysMergerWindow.Stitch
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerWindow
open PointerMachine HeapFrame DCH.Merger DCH.Merger.Physical DCH.Unified.JoinDelete
open DCH.JoinDelete.Physical (Directory)
open MergerReplace CertRefine PerturbCmp Filter PhysMergerImpl MergerBands
open FingerTree24Mut (Step)
open scoped Classical

namespace Hull
open DirectLinks (DLL fieldAt at_read)
open Arena (front back Thread)

variable {s : Mem} {h f : Rows 10} {xs ys : List ℕ} {cs : List Cell} {l r : Word}

theorem loop_runs (heap : s.heap = h ∪ f) (dis : h.Disjoint f)
    (nil : s.reg 8 = .nil) (prev : s.reg 10 = back xs .nil) (cur : s.reg 11 = head cs)
    (left : Thread (links h) .nil xs l) (src : Copy.Source h (.report 9) cs)
    (nd : (xs ++ cs.map Cell.addr).Nodup) (alive : ∀ i ∈ xs, i ∈ h) :
    ∃ t g z, loop.Runs s t (11*cs.length+1) s.size ∧
      t.reg 0 = s.reg 0 ∧ t.reg 9 = s.reg 9 ∧ t.reg 12 = s.reg 12 ∧ t.reg 8 = .nil ∧
      t.reg 10 = back (xs ++ cs.map Cell.addr) .nil ∧
      t.heap = g ∪ f ∧ g.Disjoint f ∧ Edit h g (xs ++ cs.map Cell.addr) ∧
      Thread (links g) .nil (xs ++ cs.map Cell.addr) z := by
  induction cs generalizing s h xs l with
  | nil =>
    simp only [List.map_nil,List.append_nil]
    exact ⟨s,h,l,whileNeq_done (cur.trans nil.symm),rfl,rfl,rfl,nil,prev,heap,dis,.refl ..,left⟩
  | cons c cs ih =>
    obtain ⟨⟨v,lk,_,next⟩,_,tail⟩ := src
    have mem := Finmap.mem_of_lookup_eq_some lk
    let mid := xs ++ [c.addr]
    have eq : mid ++ cs.map Cell.addr = xs ++ (c::cs).map Cell.addr := by simp [mid]
    rw [← eq] at nd
    obtain ⟨nm,_,away⟩ := List.nodup_append.mp nd
    have live (i) (m : i ∈ mid) : i ∈ h := by
      simp only [mid,List.mem_append,List.mem_singleton] at m
      exact m.elim (alive i) (fun e => e.symm ▸ mem)
    have one : Thread (links h) (v 8) [c.addr] (head cs) :=
      ⟨at_read lk 8,(at_read lk 9).trans next,trivial⟩
    obtain ⟨u,b,join,reg,out,db,edit,path⟩ :=
      stitch_runs heap dis nil prev (ys:=[c.addr]) cur left one nm live rfl
    have live' (i) (m : i ∈ mid) : i ∈ b := Finmap.mem_keys.mp
      (edit.keys.symm ▸ Finmap.mem_keys.mpr (live _ m))
    let w := (u.put 10 (.ptr c.addr)).put 11 (head cs)
    have rd : fieldAt b c.addr 9 = head cs := by
      have last := (Arena.thread_append ..).mp path
      exact last.2.2.1
    have step := advance_runs out (live' c.addr (by simp [mid])) rd
      (show u.reg 11 = .ptr c.addr by rw [reg];exact cur)
    have go : body.Runs s w 9 s.size :=
      (Routine.seq_runs 8 join step).mono le_rfl (max_le le_rfl join.output_size)
    have src' : Copy.Source b (.report 9) cs := reportSource_mono tail fun x m =>
      edit.outside _ (fun z => away _ z _ (List.mem_map_of_mem m) rfl)
    have top : w.reg 10 = back mid .nil := by simp +decide [w,Store.put,mid,back]
    obtain ⟨t,g,z,run,p,q,a,n,last,ht,dg,edit',result⟩ :=
      ih (s:=w) out db (by simp +decide [w,Store.put,reg,nil]) top
        (by simp [w,Store.put]) path src' nd live'
    have ne : s.reg 11 ≠ s.reg 8 := by rw [cur,nil];simp [head]
    have size := go.output_size
    rw [← eq]
    refine ⟨t,g,z,(whileNeq_step ne go run).mono (by rw [List.length_cons];omega)
      (by omega),?_,?_,?_,n,last,ht,dg,edit.thenDo edit' (List.subset_append_left ..)
      (fun _ m => m),result⟩
    · simp +decide [p,w,Store.put,reg]
    · simp +decide [q,w,Store.put,reg]
    simp +decide [a,w,Store.put,reg]

theorem splice_runs (heap : s.heap = h ∪ f) (dis : h.Disjoint f)
    (nil : s.reg 8 = .nil) (prev : s.reg 10 = back xs .nil) (cur : s.reg 11 = head cs)
    (after : s.reg 12 = front ys .nil)
    (left : Thread (links h) .nil xs l) (src : Copy.Source h (.report 9) cs)
    (right : Thread (links h) r ys .nil) (nd : (xs ++ cs.map Cell.addr ++ ys).Nodup)
    (alive : ∀ i ∈ xs ++ cs.map Cell.addr ++ ys, i ∈ h) :
    ∃ t g, splice.Runs s t (11*cs.length+9) s.size ∧
      t.reg 0 = s.reg 0 ∧ t.reg 9 = s.reg 9 ∧ t.heap = g ∪ f ∧ g.Disjoint f ∧
      Edit h g (xs ++ cs.map Cell.addr ++ ys) ∧ DLL g 8 9 .nil (xs ++ cs.map Cell.addr ++ ys) := by
  obtain ⟨nm,_,away⟩ := List.nodup_append.mp nd
  obtain ⟨u,b,z,run,p,q,next,n,last,out,db,edit,thread⟩ :=
    loop_runs heap dis nil prev cur left src nm
      (fun i m => alive i (List.mem_append_left _ (List.mem_append_left _ m)))
  have right' : Thread (links b) r ys .nil := right.mono fun i m => by
    simp only [links,fieldAt,edit.outside i (fun k => away i k i m rfl)]
  let w := u.put 11 (u.reg 12)
  have cp : (rCopy 12 11).Runs u w 1 u.size := rCopy_runs ..
  obtain ⟨t,g,go,reg,ht,dg,edit',result⟩ := stitch_runs (s:=w) out db
    (by simp +decide [w,Store.put,n]) (by simp +decide [w,Store.put,last])
    (by simp [w,Store.put,next,after]) thread right' nd
    (fun i m => Finmap.mem_keys.mp (edit.keys.symm ▸ Finmap.mem_keys.mpr (alive i m))) rfl
  have stop : (finish.toRoutine 8).Runs u t 7 u.size :=
    (Routine.seq_runs 8 cp go).mono le_rfl (max_le le_rfl le_rfl)
  exact ⟨t,g,(Routine.seq_runs 8 run stop).mono (by omega) (max_le le_rfl run.output_size),
    by simp +decide [reg,w,Store.put,p],by simp +decide [reg,w,Store.put,q],ht,dg,
    edit.thenDo edit' (List.subset_append_left ..) (fun _ m => m),dll_iff.mpr result⟩

end Hull

end DCH.Unified.Merger.PhysMergerWindow
