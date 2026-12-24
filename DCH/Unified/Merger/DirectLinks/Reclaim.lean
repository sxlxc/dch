module

public import DCH.Unified.Merger.DirectLinks.Undo
public import DCH.Unified.Merger.DirectLinks.Invariant
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DirectLinks
open PointerMachine HeapFrame DCH.Merger DCH.Merger.Physical DCH.Unified.JoinDelete
open DCH.JoinDelete.Physical (Directory)
open MergerReplace CertRefine PerturbCmp PhysMergerImpl
open FingerTree24Mut (Step)
open scoped Classical

namespace Undo

def start : Step regs 10 := .seqList [
  .read 9 0 2,.read 2 0 2,.read 2 0 2,.read 2 0 10,.read 2 1 11,.clear 8]
def both : Code := .seq 8 (start.toRoutine 8)
  (.seq 8 loop (.seq 8 (rCopy 11 10) loop))

variable {s : State} {raw h f : Rows 10} {dir : ℕ} {xs ys : List Site}

theorem begin_runs (roots : Roots h dir xs ys) (heap : s.heap = h ∪ f)
    (ptr : s.reg 9 = .ptr dir) :
    ∃ t, (start.toRoutine 8).Runs s t 11 s.size ∧ t.heap = s.heap ∧
    t.reg 9 = .ptr dir ∧ t.reg 10 = front xs ∧ t.reg 11 = front ys ∧ t.reg 8 = .nil := by
  obtain ⟨k,r,⟨i,j,x,y,z,l,a,m,b,n,c⟩,rd,left,right⟩ := roots.access
  have inc : Seed.Contains h s.heap := fun _ _ e => by
    rw [heap,Finmap.lookup_union_left (Finmap.mem_of_lookup_eq_some e),e]
  let t := (((((s.put 2 (.ptr i)).put 2 (.ptr j)).put 2 (.ptr k)).put 10 (front xs)).put
    11 (front ys)).put 8 .nil
  have ev : start.exec s = some t := by
    simp +decide [start,Step.seqList,Step.exec,t,Store.put,ptr,inc _ _ l,a,inc _ _ m,b,
      inc _ _ n,c,inc _ _ rd,left,right]
  exact ⟨t,(Step.sound _ _ ev).1,rfl,by simp +decide [t,Store.put,ptr]⟩

theorem extendPath (path : Path raw xs) (more : ∀ a ∈ xs, Recover raw h a) :
    Path (raw ∪ f) xs := by
  induction xs with
  | nil => trivial
  | cons a xs ih =>
    obtain ⟨_,_,_,_,_,lk,_⟩ := more a List.mem_cons_self
    obtain ⟨eq,tl⟩ := path
    refine ⟨?_,ih tl (fun _ m => more _ (.tail _ m))⟩
    rw [fieldAt,Finmap.lookup_union_left (Finmap.mem_of_lookup_eq_some lk)]
    exact eq

theorem both_runs (o : Overlay raw h (xs ++ ys)) (roots : Roots h dir xs ys)
    (l : Path raw xs) (r : Path raw ys) (heap : s.heap = h ∪ f) (ptr : s.reg 9 = .ptr dir) :
    ∃ t, both.Runs s t (27*(xs.length+ys.length)+19) s.size ∧
      t.heap = raw ∪ f ∧ t.reg 9 = .ptr dir := by
  obtain ⟨u,go,hu,root,left,right,nil⟩ := begin_runs roots heap ptr
  have nd := o.unique
  rw [addresses,List.flatMap_append] at nd
  obtain ⟨nl,nr,apart⟩ := List.nodup_append.mp nd
  have a := fun z (m : z ∈ xs) => o.back z (List.mem_append_left _ m)
  have b := fun z (m : z ∈ ys) => o.back z (List.mem_append_right _ m)
  obtain ⟨v,one,zero,save,next,reads⟩ := loop_runs left nil nl (extendPath (f:=f) l a)
    (by rw [hu,heap];exact fun z m => Recover.frame (a z m))
  let w := v.put 10 (v.reg 11)
  have same (i) (mi : i ∈ addresses ys) : w.heap.lookup i = (h ∪ f).lookup i := by
    change v.heap.lookup i = _
    rw [reads,ite_eq_right (fun (hit : i ∈ addresses xs) => apart _ hit _ mi rfl),hu,heap]
  have old : ∀ z ∈ ys, Recover (raw ∪ f) w.heap z := by
    intro z m
    obtain ⟨x,y,lx,ly,e⟩ := Recover.frame (f:=f) (b z m)
    exact ⟨x,y,(same _ (List.mem_flatMap.mpr ⟨z,m,by simp⟩)).trans lx,
      (same _ (List.mem_flatMap.mpr ⟨z,m,by simp⟩)).trans ly,e⟩
  obtain ⟨t,two,_,keep,_,out⟩ := loop_runs (s:=w) (by simp [w,Store.put,next,right])
    (by simp +decide [w,Store.put,zero]) nr (extendPath r b) old
  have su := go.output_size
  have sv := one.output_size
  have sw : w.size = v.size := rfl
  refine ⟨t,(Routine.seq_runs 8 go (Routine.seq_runs 8 one (Routine.seq_runs 8
    (rCopy_runs v 11 10) two))).mono (by omega) (by omega),?_,?_⟩
  · apply Finmap.ext_lookup
    intro i
    rw [out,show w.heap = v.heap from rfl,reads,hu,heap]
    split_ifs with my mx <;> try rfl
    have eq := o.outside i (by simp [addresses] at mx my ⊢;exact ⟨mx,my⟩)
    by_cases m : i ∈ h
    · have k : i ∈ raw := Finmap.mem_keys.mp (o.keys ▸ Finmap.mem_keys.mpr m)
      rw [Finmap.lookup_union_left m,Finmap.lookup_union_left k,eq]
    have k : i ∉ raw := by rw [← Finmap.mem_keys,← o.keys,Finmap.mem_keys];exact m
    rw [Finmap.lookup_union_right m,Finmap.lookup_union_right k]
  simp +decide [keep,w,Store.put,save,root]

end Undo

def reclaimDirectRoutine : Code := .seq 8 Undo.both reclaimFullRoutine

theorem reclaimDirectRoutine_runs {d : Directory} {dir phi : ℕ} {I : Inputs} {loc : LocatorTable}
    {s : State} {h f : Rows 10} (rep : DirectLocatorInv d dir I loc phi h)
    (heap : s.heap = h ∪ f) (sep : h.Disjoint f) (ptr : s.reg 9 = .ptr dir) :
    ∃ t work, reclaimDirectRoutine.Runs s t work s.size ∧ t.heap = f ∧
      work ≤ (C + 32) * (1 + h.keys.card) := by
  obtain ⟨raw,xs,ys,b,o,roots,l,r,_⟩ := rep.layout
  obtain ⟨u,one,hu,top⟩ := Undo.both_runs o roots l.path r.path heap ptr
  have df : raw.Disjoint f := fun i m => sep i
    (Finmap.mem_keys.mp (o.keys.symm ▸ Finmap.mem_keys.mpr m))
  obtain ⟨t,k,two,out,fee⟩ := reclaim_runs_low d dir I loc phi u raw f b hu df top
  have sub : (addresses (xs ++ ys)).toFinset ⊆ h.keys := by
    intro i m
    obtain ⟨a,ma,k⟩ := List.mem_flatMap.mp (List.mem_toFinset.mp m)
    obtain ⟨_,_,x,y,_⟩ := o.back a ma
    simp only [List.mem_cons,List.not_mem_nil,or_false] at k
    rcases k with rfl|rfl <;> exact Finmap.mem_of_lookup_eq_some (by assumption)
  have le := Finset.card_le_card sub
  have len (zs : List Site) : (addresses zs).length = 2*zs.length := by
    induction zs <;> simp_all only [addresses,List.flatMap_cons,List.length_append,
      List.flatMap_nil,List.length_cons,List.length_nil,Nat.mul_add,Nat.mul_zero,Nat.mul_one,
      Nat.add_comm]
  rw [List.toFinset_card_of_nodup o.unique,len,List.length_append,o.keys] at le
  refine ⟨t,_,(Routine.seq_runs 8 one two).mono le_rfl (max_le le_rfl one.output_size),out,?_⟩
  rw [o.keys,Nat.add_mul];omega

end DCH.Unified.Merger.DirectLinks
