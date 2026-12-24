module
public import DCH.Unified.Merger.DisjointCoreBack.AnchorScan
public import DCH.Unified.Merger.DisjointCore.OriginStep
public import DCH.Unified.Merger.DisjointCore.WriteHits
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreBack.Reindex
open PointerMachine HeapFrame DCH.Unified.JoinDelete DCH.Merger
open TieBookWrapper (Heap Row Split Mem Micro)
open FingerTree24Mut (Step)
open scoped Classical

open DisjointCore DisjointCoreCreate.Archive
open DisjointCoreCreate.Incident (Read)
variable {s : Mem} {h g : Heap} {z : SiteData} {high : Bool} {i j a : ℕ}


structure Update where
  row : ℕ
  field : Fin 10
  site : ℕ

def apply (h : Heap) (us : List Update) : Heap :=
  us.foldl (fun k u => updField k (some u.row) u.field (.ptr u.site)) h

theorem keys (h : Heap) (us : List Update) : (apply h us).keys = h.keys := by
  induction us generalizing h with
  | nil => rfl
  | cons u us ih => exact (ih _).trans (updField_keys ..)

theorem away {us : List Update} (sep : ∀ u ∈ us, u.row ≠ i) :
    (apply h us).lookup i = h.lookup i := by
  induction us generalizing h with
  | nil => rfl
  | cons u us ih =>
    exact (ih (h:=updField h (some u.row) u.field (.ptr u.site))
      (fun w m => sep w (.tail _ m))).trans
        (updField_lookup_ne _ _ (by simpa using sep u List.mem_cons_self))

def origin (h : Heap) (z : SiteData) (high : Bool) (us : List Update) :=
  let b := z.endAt high
  Read h z.addr (if high then 3 else 2) (.ptr b.addr) ∧
  Read h b.addr 0 (.scalar b.kind.code) ∧
  if b.kind = .established then
    Read h b.addr 4 (.ptr b.vertex.addr) ∧ ∃ i, Read h b.vertex.addr 6 (.ptr i) ∧
      i ∈ h ∧ us = [⟨i,if high then 4 else 5,z.addr⟩]
  else us = []

def Keep (s t : Mem) := t.reg 0 = s.reg 0 ∧ t.reg 8 = s.reg 8 ∧ t.reg 15 = s.reg 15

theorem Keep.trans {t w : Mem} (a : Keep s t) (b : Keep t w) : Keep s w :=
  ⟨b.1.trans a.1,b.2.1.trans a.2.1,b.2.2.trans a.2.2⟩

variable {us : List Update}

theorem origin_exec (a : origin s.heap z high us) (cur : s.reg 0 = .ptr z.addr) :
    ∃ t, (Origins.side high).exec s = some t ∧ t.heap = apply s.heap us ∧ Keep s t := by
  let b := z.endAt high
  obtain ⟨⟨_,lk,v⟩,⟨r,rd,k⟩,act⟩ := a
  let y := ((s.put 1 (.ptr b.addr)).put 2 (.scalar b.kind.code)).put 3 (.scalar 2)
  split at act
  · rename_i e
    obtain ⟨⟨q,get,l⟩,i,⟨_,ref,ptr⟩,mem,rfl⟩ := act
    obtain rfl := Option.some.inj (get.symm.trans rd)
    obtain ⟨_,live⟩ := Finmap.mem_iff.mp mem
    let t : Mem := ⟨((y.put 1 (.ptr b.vertex.addr)).put 1 (.ptr i)).reg,
      updField s.heap (some i) (if high then 4 else 5) (.ptr z.addr)⟩
    refine ⟨t,?_,rfl,rfl,rfl,rfl⟩
    simp +decide [Origins.side,Step.seqList,Step.exec,Store.put,cur,lk,v,rd,k,l,ref,ptr,
      live,t,y,updField,e,Kind.code,b]
  have ne : b.kind.code ≠ 2 := by cases k : b.kind <;> norm_num [Kind.code]; contradiction
  subst us
  refine ⟨y,?_,rfl,rfl,rfl,rfl⟩
  unfold b at ne y
  simp +decide [Origins.side,Step.seqList,Step.exec,Store.put,cur,lk,v,rd,k,ne,y,b]

end DCH.Unified.Merger.DisjointCoreBack.Reindex
