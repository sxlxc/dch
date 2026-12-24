module
public import DCH.Unified.Merger.DisjointCoreBack.ReindexOrigin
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


def appendHit (f : Fin 4 → Fin 10) : Micro := .seq (writeHit f) (.copy 1 0)

def Space (h : Heap) (f : Fin 4 → Fin 10) (i w : ℕ) (us : List Update) :=
  ∃ (r : Row) (k : Fin 4), h.lookup i = some r ∧ (∀ j < k, r (f j) ≠ .nil) ∧
    r (f k) = .nil ∧ us = [⟨i,f k,w⟩]

variable {us : List Update} {w : ℕ} {f : Fin 4 → Fin 10}

theorem append_exec (a : Space s.heap f i w us) (cur : s.reg 0 = .ptr i) (site : s.reg 1 = .ptr w) :
    ∃ t, (appendHit f).exec s = some t ∧ t.heap = apply s.heap us ∧
      t.reg 0 = .ptr w ∧ t.reg 8 = s.reg 8 ∧ t.reg 15 = s.reg 15 := by
  obtain ⟨r,k,lk,p,free,rfl⟩ := a
  have ev : ∃ t, (writeHit f).exec s = some t ∧
      t.heap = s.heap.insert i (Function.update r (f k) (.ptr w)) ∧
      t.reg 0 = s.reg 0 ∧ t.reg 1 = s.reg 1 ∧ t.reg 8 = s.reg 8 ∧ t.reg 15 = s.reg 15 := by
    fin_cases k
    · change r (f 0) = .nil at free
      simp +decide [writeHit,freeSlot,Step.exec,Store.put,cur,site,lk,free]
    · have a := p 0 (by decide)
      change r (f 1) = .nil at free
      simp +decide [writeHit,freeSlot,Step.exec,Store.put,cur,site,lk,a,free]
    · have a := p 0 (by decide)
      have b := p 1 (by decide)
      change r (f 2) = .nil at free
      simp +decide [writeHit,freeSlot,Step.exec,Store.put,cur,site,lk,a,b,free]
    have a := p 0 (by decide)
    have b := p 1 (by decide)
    have c := p 2 (by decide)
    change r (f 3) = .nil at free
    simp +decide [writeHit,freeSlot,Step.exec,Store.put,cur,site,lk,a,b,c,free]
  obtain ⟨u,go,hp,_,q,n,k⟩ := ev
  refine ⟨u.put 0 (u.reg 1),?_,?_,(show (u.put 0 (u.reg 1)).reg 0 = u.reg 1 from rfl).trans
    (q.trans site),n,k⟩
  · rw [appendHit,Step.exec,go];rfl
  simp [Store.put,hp,apply,updField,lk]

/-- A shortcut hit carries its header pointer. Only ordinary edge hits
follow the locator backlink from a lane cache. -/
def dispatch : Micro := .seqList [.read 5 4 4,.copy 0 1,
  .ifEq 4 8 (.seqList [.read 5 2 4,.read 4 6 4,.read 4 6 0,appendHit edgeFields])
    (.seq (.copy 4 0) (appendHit cutFields))]

def Route (h : Heap) (l : Line) (b : Loc) (w : ℕ) (us : List Update) :=
  l.hitB = some b ∧ Read h l.addr 4 (optPtr l.route) ∧
    match l.route with
    | none => ∃ a ∈ l.hitA, Read h l.addr 2 (.ptr a.cache) ∧ Read h a.cache 6 (.ptr a.addr) ∧
        ∃ i, Read h a.addr 6 (.ptr i) ∧ Space h edgeFields i w us
    | some i => Space h cutFields i w us

theorem dispatch_exec {l : Line} {b : Loc} (a : Route s.heap l b w us)
    (line : s.reg 5 = .ptr l.addr) (nil : s.reg 8 = .nil) (site : s.reg 0 = .ptr w) :
    ∃ t, dispatch.exec s = some t ∧ t.heap = apply s.heap us ∧ Keep s t := by
  obtain ⟨_,⟨_,lk,p⟩,act⟩ := a
  let y := (s.put 4 (optPtr l.route)).put 1 (.ptr w)
  cases e : l.route with
  | none =>
    rw [e] at act
    obtain ⟨v,_,⟨_,rd,q⟩,⟨_,br,r⟩,i,⟨_,get,u⟩,room⟩ := act
    obtain rfl := Option.some.inj (rd.symm.trans lk)
    let z := ((y.put 4 (.ptr v.cache)).put 4 (.ptr v.addr)).put 0 (.ptr i)
    obtain ⟨t,ev,hp,hd,k,o⟩ := append_exec (s:=z) room rfl rfl
    refine ⟨t,?_,hp,hd.trans site.symm,k,o⟩
    simp +decide [dispatch,Step.seqList,Step.exec,line,nil,site,lk,p,q,br,r,get,u,e,optPtr,
      Store.put]
    simpa +decide [z,y,Store.put,e,optPtr] using ev
  | some i =>
    rw [e] at act
    obtain ⟨t,ev,hp,hd,k,o⟩ := append_exec (s:=y.put 0 (.ptr i)) act rfl rfl
    refine ⟨t,?_,hp,hd.trans site.symm,k,o⟩
    simp +decide [dispatch,Step.seqList,Step.exec,line,nil,site,lk,p,e,optPtr,Store.put]
    simpa +decide [y,Store.put,e,optPtr] using ev

end DCH.Unified.Merger.DisjointCoreBack.Reindex
