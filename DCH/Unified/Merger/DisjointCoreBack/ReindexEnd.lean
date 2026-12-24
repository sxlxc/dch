module
public import DCH.Unified.Merger.DisjointCoreBack.ReindexHit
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


def hits (high : Bool) : Micro := .seqList [.read 0 (if high then 3 else 2) 1,
  .read 1 0 2,.const 2 3,.ifEq 2 3 (.seqList [.read 1 2 5,.read 5 3 6,
    .ifEq 6 8 .skip dispatch]) .skip]

def Facing (h : Heap) (z : SiteData) (high : Bool) (us : List Update) :=
  let b := z.endAt high
  Read h z.addr (if high then 3 else 2) (.ptr b.addr) ∧
  Read h b.addr 0 (.scalar b.kind.code) ∧
  if b.kind = .established then ∃ l ∈ b.line, Read h b.addr 2 (.ptr l.addr) ∧
    Read h l.addr 3 (optPtr (l.hitB.map Loc.cache)) ∧
    match l.hitB with
    | none => us = []
    | some v => Route h l v z.addr us
  else us = []

variable {us vs : List Update}

theorem hits_exec (a : Facing s.heap z high us) (cur : s.reg 0 = .ptr z.addr) (nil : s.reg 8 = .nil) :
    ∃ t, (hits high).exec s = some t ∧ t.heap = apply s.heap us ∧ Keep s t := by
  obtain ⟨⟨_,lk,p⟩,⟨_,rd,q⟩,act⟩ := a
  let y := ((s.put 1 (.ptr (z.endAt high).addr)).put 2
    (.scalar (z.endAt high).kind.code)).put 3 (.scalar 2)
  split at act
  · rename_i e
    obtain ⟨l,_,⟨_,get,v⟩,⟨_,look,n⟩,k⟩ := act
    obtain rfl := Option.some.inj (get.symm.trans rd)
    cases eq : l.hitB with
    | none =>
      rw [eq] at k
      change us = [] at k
      subst us
      refine ⟨(y.put 5 (.ptr l.addr)).put 6 .nil,?_,rfl,rfl,rfl,rfl⟩
      simp +decide [hits,Step.seqList,Step.exec,Store.put,cur,lk,p,rd,q,e,Kind.code,v,look,n,
        eq,optPtr,nil,y]
    | some b =>
      rw [eq] at k
      let u := (y.put 5 (.ptr l.addr)).put 6 (.ptr b.cache)
      obtain ⟨t,ev,hp,keep⟩ := dispatch_exec (s:=u) (b:=b) k rfl nil cur
      refine ⟨t,?_,hp,keep⟩
      simp +decide [hits,Step.seqList,Step.exec,Store.put,cur,lk,p,rd,q,e,Kind.code,v,look,n,
        eq,optPtr,nil]
      simpa +decide [u,y,Store.put,e,Kind.code] using ev
  have ne : (z.endAt high).kind.code ≠ 2 := by
    cases k : (z.endAt high).kind <;> norm_num [Kind.code]; contradiction
  subst us
  refine ⟨y,?_,rfl,rfl,rfl,rfl⟩
  simp +decide [hits,Step.seqList,Step.exec,Store.put,cur,lk,p,rd,q,ne,y]

def endpoint (high : Bool) : Micro := .seq (Origins.side high) (hits high)

def Writes (h : Heap) (z : SiteData) (high : Bool) (us : List Update) :=
  ∃ os hs, us = os ++ hs ∧ origin h z high os ∧ Facing (apply h os) z high hs

theorem end_exec (a : Writes s.heap z high us) (cur : s.reg 0 = .ptr z.addr) (nil : s.reg 8 = .nil) :
    ∃ t, (endpoint high).exec s = some t ∧ t.heap = apply s.heap us ∧ Keep s t := by
  obtain ⟨os,hs,rfl,o,k⟩ := a
  obtain ⟨y,ev,hp,u⟩ := origin_exec o cur
  rw [← hp] at k
  obtain ⟨t,run,hq,v⟩ := hits_exec k (u.1.trans cur) (u.2.1.trans nil)
  exact ⟨t,by rw [endpoint,Step.exec,ev];exact run,
    by simp only [hq,hp,apply,List.foldl_append],u.trans v⟩

end DCH.Unified.Merger.DisjointCoreBack.Reindex
