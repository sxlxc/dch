module

public import DCH.Unified.Merger.CertRefine.Tape
public import DCH.Unified.Merger.CertRefine.Credit
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.MergerBands
open PointerMachine HeapFrame DCH.Merger DCH.Merger.Physical DCH.Unified.JoinDelete
open DCH.JoinDelete.Physical (Directory)
open CertRefine PerturbCmp Filter
open FingerTree24Mut (Step)
open scoped Classical

namespace Patch
open SymbolicApply
abbrev Entry := ℕ × TaggedPoint

def row (p : TaggedPoint) (w : Word) : Row := Function.update (pointRow p.pt p.tag) 4 w

structure Chain (h : Rows 10) (w : Word) (xs : List Entry) : Prop where
  keys : h.keys = (xs.map Prod.fst).toFinset
  nd : (xs.map Prod.fst).Nodup
  path : Spine 4 h w (xs.map Prod.fst)
  points : ∀ x ∈ xs, TaggedPointRow h x.1 x.2
  fields : ∀ i r, h.lookup i = some r → ∀ j a, r j = .ptr a → j = 4

variable {h f : Rows 10} {xs : List Entry} {w : Word} {s : Mem}

theorem Chain.stored (a : Chain h w xs) (inc : Seed.Contains h f) :
    w = patchNextWord xs ∧ PatchListRows f w xs := by
  obtain ⟨keys,nd,path,pts,_⟩ := a
  clear keys
  induction xs generalizing w with
  | nil => exact ⟨path,by change w = .nil at path; rw [path];trivial⟩
  | cons x xs ih =>
    obtain ⟨i,p⟩ := x
    obtain ⟨rfl,r,lk,rest⟩ := path
    obtain ⟨q,l,x,y,z⟩ := pts _ List.mem_cons_self
    obtain rfl := Option.some.inj (lk.symm.trans l)
    obtain ⟨front,tail⟩ := ih (List.nodup_cons.mp nd).2 rest (fun e m => pts e (.tail _ m))
    exact ⟨rfl,rfl,r,inc _ _ lk,x,y,z,front,tail,nd⟩

structure Acc (s : Mem) (h f : Rows 10) (xs : List Entry) : Prop extends Chain h (s.reg 1) xs where
  heap : s.heap = h ∪ f
  sep : h.Disjoint f
  nil : s.reg 8 = .nil

def push : Step 16 10 := .seqList [.alloc 6,.write 6 0 3,.write 6 1 4,.write 6 2 5,
  .write 6 4 1,.copy 6 1]

theorem push_runs (a : Acc s h f xs) (p : TaggedPoint)
    (x : s.reg 3 = .scalar p.pt.1) (y : s.reg 4 = .scalar p.pt.2)
    (z : s.reg 5 = .scalar p.tag.code) :
    ∃ t g i, (push.toRoutine 8).Runs s t 11 (s.size+1) ∧ Acc t g f ((i,p)::xs) ∧
      t.reg 0 = s.reg 0 ∧ t.reg 11 = s.reg 11 := by
  let i := s.heap.keys.sup Nat.succ
  let r := row p (s.reg 1)
  let t : Mem := ⟨((s.put 6 (.ptr i)).put 1 (.ptr i)).reg,s.heap.insert i r⟩
  have ev : push.exec s = some t := by
    simp +decide [push,Step.seqList,Step.exec,x,y,z,t,r,i,row,pointRow,Store.put]
  have fresh : i ∉ s.heap := fresh_notMem_heap _
  rw [a.heap,Finmap.mem_union,not_or] at fresh
  have new : i ∉ xs.map Prod.fst := by rw [← List.mem_toFinset,← a.keys];exact fresh.1
  refine ⟨t,h.insert i r,i,(Step.sound _ _ ev).1,
    ⟨⟨?_,List.nodup_cons.mpr ⟨new,a.nd⟩,?_,?_,?_⟩,?_,rows_disjoint_insert_left a.sep fresh.2,
      by simp +decide [t,Store.put,a.nil]⟩,by simp +decide [t,Store.put],by simp +decide [t,Store.put]⟩
  · rw [keys_insert_eq,a.keys,List.map_cons,List.toFinset_cons]
  · refine ⟨by simp [t,Store.put],r,Finmap.lookup_insert _,?_⟩
    rw [show r 4 = s.reg 1 by simp [r,row]]
    exact a.path.mono fun j m => Finmap.lookup_insert_of_ne _ (fun e => new (e ▸ m))
  · intro e m
    rcases List.mem_cons.mp m with rfl | m
    · exact ⟨r,Finmap.lookup_insert _,by simp [r,row,pointRow],by simp [r,row,pointRow],
        by simp [r,row,pointRow]⟩
    obtain ⟨v,l,rest⟩ := a.points e m
    have ne : e.1 ≠ i := fun eq => new (eq ▸ (List.mem_map_of_mem m : e.1 ∈ xs.map Prod.fst))
    exact ⟨v,(Finmap.lookup_insert_of_ne _ ne).trans l,rest⟩
  · intro j v lk b addr ptr
    by_cases eq : j = i
    · subst j
      rw [Finmap.lookup_insert] at lk
      obtain rfl := Option.some.inj lk
      fin_cases b <;> simp [r,row,pointRow] at ptr ⊢
    rw [Finmap.lookup_insert_of_ne _ eq] at lk
    exact a.fields j v lk b addr ptr
  change s.heap.insert i r = _
  rw [a.heap,rows_insert_union fresh.2]

def load (tag : Tag) : Step 16 10 :=
  .seqList [.read 0 0 2,.read 0 1 0,.read 2 0 3,.read 2 1 4,.const tag.code 5]

def loop (tag : Tag) : CertRefine.Program :=
  repeatWhileNeq 0 8 8 (.seq 8 ((load tag).toRoutine 8) (push.toRoutine 8))

def tagged (tag : Tag) (ps : List Point) : List TaggedPoint := ps.map fun p => ⟨p,tag⟩

theorem loop_runs {d : Directory} {U : Finset Point} {ps : List Point} {ads : List ℕ}
    (tag : Tag) (dir : DirStored10 d f U) (sub : ∀ p ∈ ps, p ∈ U)
    (pkt : Packet10 d f (s.reg 0) ps ads) (a : Acc s h f xs) :
    ∃ t g ys, (loop tag).Runs s t (23*ps.length+1) (s.size+ps.length) ∧
      Acc t g f ys ∧ ys.map Prod.snd = (tagged tag ps).reverse ++ xs.map Prod.snd ∧
      t.reg 11 = s.reg 11 := by
  induction ps generalizing s h xs ads with
  | nil =>
    cases ads with
    | nil => exact ⟨s,h,xs,whileNeq_done (Eq.trans pkt a.nil.symm),a,rfl,rfl⟩
    | cons => contradiction
  | cons p ps ih =>
    cases ads with
    | nil => contradiction
    | cons i ads =>
      obtain ⟨cur,r,lk,b,tail⟩ := pkt
      obtain ⟨v,l,x,y⟩ := dir.1 p (sub _ List.mem_cons_self)
      have rd : s.heap.lookup i = some r := a.heap ▸ under a.sep lk
      have base : s.heap.lookup (d.base p) = some v := a.heap ▸ under a.sep l
      let u := ((((s.put 2 (.ptr (d.base p))).put 0 (r 1)).put 3 (.scalar p.1)).put
        4 (.scalar p.2)).put 5 (.scalar tag.code)
      have ev : (load tag).exec s = some u := by
        simp +decide [load,Step.seqList,Step.exec,cur,rd,b,base,x,y,u,Store.put]
      have read : ((load tag).toRoutine 8).Runs s u 9 s.size := (Step.sound _ _ ev).1
      have start : Acc u h f xs := by
        refine ⟨?_,a.heap,a.sep,by simp +decide [u,Store.put,a.nil]⟩
        rw [show u.reg 1 = s.reg 1 by simp +decide [u,Store.put]];exact a.toChain
      obtain ⟨v',g,j,step,acc,keep,save⟩ := push_runs start ⟨p,tag⟩
        (by simp +decide [u,Store.put]) (by simp +decide [u,Store.put]) (by simp [u,Store.put])
      have next : v'.reg 0 = r 1 := keep.trans (by simp +decide [u,Store.put])
      obtain ⟨t,k,ys,go,ok,order,carry⟩ := ih (fun q m => sub q (.tail _ m)) (ads:=ads)
        (s:=v') (by rw [next];exact tail) acc
      have size := step.output_size
      have eq : u.size = s.size := rfl
      have ne : s.reg 0 ≠ s.reg 8 := by simp [cur,a.nil]
      exact ⟨t,k,ys,(whileNeq_step (g:=8) ne (Routine.seq_runs 8 read step) go).mono
        (by rw [List.length_cons];omega) (by rw [List.length_cons];omega),ok,
        by simp [order,tagged],carry.trans (save.trans (by simp +decide [u,Store.put]))⟩

end Patch
end DCH.Unified.Merger.MergerBands
