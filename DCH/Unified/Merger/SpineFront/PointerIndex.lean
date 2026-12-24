module
public import DCH.Unified.Merger.SpineFront.LocatorCache
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.SpineFront
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront DisjointCoreWindow PerturbCmp Filter SpineCore
open TieBookWrapper (Heap Row Split Name volume)
open DCH.JoinDelete.Physical (Directory)
open scoped Classical

open InitLane (Wide)
open FingerTree24Mut (Step)
open InitLane TaggedBridgeSearch DisjointCoreCreate.IndexLane IncidentLane
open TieBookWrapper (Mem)
open MergerReplace.Search (model atAddr)

structure PointerIndex (D : Directory) (s t : Mem) (b : Bool) (xs : List Point) (f : Heap) : Prop where
  spec : PatchIndex.Installed s t false b xs
  rows : ∃ vs ads ys, vs.map Loc.point = packet false b xs ∧ CacheFields s.heap b vs ∧ PacketBases D vs ∧ PatchAccess s f vs ads ∧
    Book s.heap t.heap (t.reg 4) ys ∧ ys.map Prod.fst = vs.reverse ∧
    ∀ z ∈ ys, z.2 = IncidentRec.blank z.2.addr

variable {D : Directory} {b : Bool} {xs : List Point} {s : Mem} {f : Heap}

theorem pointer_rows (a : PatchRows D b false xs f s) :
    ∃ t, PatchIndex.run.Runs s t (9*xs.length+8) (s.size+xs.length) ∧ PointerIndex D s t b xs f := by
  obtain ⟨vs,ads,p,cache,bases,ok⟩ := cache_access a
  let y := ((s.put 8 .nil).put 4 .nil).put 0 (first vs)
  have hd : (s.reg 10 = .nil ∧ vs = []) ∨
      ∃ i r, s.reg 10 = .ptr i ∧ s.heap.lookup i = some r ∧ r 7 = first vs := by
    rw [ok.start]
    have len := ok.len
    cases vs with
    | nil => exact .inl ⟨by rw [List.eq_nil_of_length_eq_zero len];rfl,rfl⟩
    | cons v vs =>
      have lk := ok.search.nodeRow 0 (by simp [model])
      cases ads with
      | nil => simp at len
      | cons => exact .inr ⟨_,_,rfl,lk,rfl⟩
  have ev : PatchIndex.start.exec s = some y := by
    rcases hd with ⟨e,rfl⟩|⟨i,r,e,lk,n⟩
    · simp +decide [PatchIndex.start,Step.seqList,Step.exec,Store.put,e,y,first,front,optPtr]
    simp +decide [PatchIndex.start,Step.seqList,Step.exec,Store.put,e,y,lk,n]
  have one : (PatchIndex.start.toRoutine 8).Runs s y 6 s.size := (Step.sound _ _ ev).1
  obtain ⟨t,ys,two,bk,order,blank,nil⟩ := allocate_runs (s:=y) (h:=s.heap) Book.nil
    ok.vacant ok.locators rfl rfl
  have len : vs.length = xs.length := by simpa [packet] using congrArg List.length p
  rw [List.append_nil] at bk
  rw [len] at two
  refine ⟨t,(Routine.seq_runs 8 one two).mono (by omega)
    (max_le (Nat.le_add_right ..) le_rfl),⟨⟨ys,bk,by rw [order,List.reverse_reverse,p],?_,blank⟩,nil⟩,
    vs,ads,ys,p,cache,bases,ok,bk,order,blank⟩
  change (ys.map (Loc.addr ∘ Prod.fst)).Nodup
  rw [← List.map_map,order,List.map_reverse,List.nodup_reverse];exact ok.locators

theorem pointer_finish {v : Wide} (a : PatchRows D b false xs f (v.base (R:=16) (K:=19))) :
    ∃ t, PatchIndex.finish.Runs v t (9*xs.length+10) (v.size+xs.length) ∧
      PatchIndex.Result v t b false xs ∧
      PointerIndex D (v.base (R:=16) (K:=19)) (t.base (R:=16) (K:=19)) b xs f := by
  let y := v.put 34 (v.reg 10)
  have eq : y.base (R:=16) (K:=19) = v.base (R:=16) (K:=19) := by
    apply Store.mk.injEq .. |>.mpr
    refine ⟨?_,rfl⟩
    funext i
    change y.reg (Fin.castAdd 19 i) = v.reg _
    exact Function.update_of_ne (by simp [Fin.ext_iff];omega) ..
  obtain ⟨u,go,bk⟩ := pointer_rows (s:=y.base (R:=16) (K:=19)) (by rw [eq];exact a :
    PatchRows D b false xs f _)
  have call := PatchIndex.run.bank_runs (DisjointCoreFront.bank y) go
  unfold DisjointCoreFront.bank at call
  rw [Store.extend_base] at call
  let t := u.extend (DisjointCoreFront.bank y)
  rw [eq] at bk
  have proj : t.base (R:=16) (K:=19) = u := Store.base_extend ..
  refine ⟨t,(Routine.seq_runs 8 (rCopy_runs v 10 34) call).mono (by omega)
    (max_le (Nat.le_add_right ..) le_rfl),⟨by rw [proj];exact bk.spec,?_,?_⟩,by rw [proj];exact bk⟩
  · change (u.extend (DisjointCoreFront.bank y)).reg (Fin.natAdd 16 (18 : Fin 19)) = _
    simp only [Store.extend,Fin.addCases_right]
    rfl
  intro i hi
  change (u.extend (DisjointCoreFront.bank y)).reg (Fin.natAdd 16 i) = _
  simp only [Store.extend,Fin.addCases_right]
  change y.reg (Fin.natAdd 16 i) = v.reg _
  exact Function.update_of_ne (by simp [Fin.ext_iff];omega) ..

theorem PointerIndex.basic {t : Mem} (a : PointerIndex D s t b xs f) : IndexedPatch s t b xs f := by
  obtain ⟨vs,ads,ys,pts,_,_,acc,bk,order,_⟩ := a.rows
  exact ⟨a.spec,_,_,_,pts,acc,bk,order⟩

def Built (D : Directory) (xs : List Point) (b : Bool) (f : Heap) (s : Wide) :=
  ∃ v : Wide, PatchRows D b false xs f (v.base (R:=16) (K:=19)) ∧
    PatchIndex.Result v s b false xs ∧
    PointerIndex D (v.base (R:=16) (K:=19)) (s.base (R:=16) (K:=19)) b xs f

end DCH.Unified.Merger.SpineFront
