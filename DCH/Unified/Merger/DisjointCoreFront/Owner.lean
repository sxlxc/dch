module
public import DCH.Unified.Merger.DisjointCoreFront.Retire
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreFront
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore
open TieBookWrapper (Heap Row leftRead rightRead)
open scoped Classical

open FingerTree24Mut (Step)
open InitLane (Wide)

def target (a : Anchors) (right : Bool) (v : Loc) : Word :=
  if v.node = a.pivot.node then (if right then a.loSearch else a.hiSearch) else .ptr v.node

def unowned (s : SiteData) : SiteData := {s with owner := none}

/-- The left contact uses the surviving successor and the right contact
uses the predecessor. Read all four words before releasing the owner. -/
def extract : Step 35 10 := .seqList [
  .read 0 5 5,.read 5 0 1,.read 5 1 2,.read 5 2 3,.read 5 3 4,
  .ifEq 1 22 (.copy 25 1) .skip,.ifEq 2 22 (.copy 24 2) .skip,
  .clear 8,.write 0 5 8,.free 5]

def extractOwner : Routine R_front 10 := (extract.toRoutine 8).bank spare

variable {a : Anchors} {z : SiteData} {o : OwnerRec} {p q root : Word}

structure Extracted (a : Anchors) (o : OwnerRec) (t : Wide) : Prop where
  left : t.reg 1 = target a false o.left
  right : t.reg 2 = target a true o.right
  leftSrc : t.reg 3 = .ptr o.leftSrc.node
  rightSrc : t.reg 4 = .ptr o.rightSrc.node

private theorem extract_runs {s : Wide} (save : Saved a root (bank s))
    (cur : s.reg 0 = .ptr z.addr) (site : s.heap.lookup z.addr = some (siteRow z p q))
    (own : z.owner = some o) (lk : s.heap.lookup o.addr = some (ownerRow o z.addr))
    (ne : o.addr ≠ z.addr) :
    ∃ t, (extract.toRoutine 8).Runs s t 21 s.size ∧ Extracted a o t ∧
      t.heap = (s.heap.insert z.addr (siteRow (unowned z) p q)).erase o.addr ∧
      Saved a root (bank t) ∧ t.reg 0 = s.reg 0 := by
  have field : (siteRow z p q) 5 = .ptr o.addr := by
    change optPtr (z.owner.map OwnerRec.addr) = _
    rw [own];rfl
  have clear : Function.update (siteRow z p q) 5 .nil = siteRow (unowned z) p q := by
    funext j;fin_cases j <;> rfl
  have node : s.reg 22 = .ptr a.pivot.node := save.node
  have lo : s.reg 24 = a.loSearch := save.west
  have hi : s.reg 25 = a.hiSearch := save.east
  have mem := Finmap.mem_of_lookup_eq_some lk
  let u := ((s.put 5 (.ptr o.addr)).put 1 (target a false o.left)).put 2 (target a true o.right)
  let v := ((u.put 3 (.ptr o.leftSrc.node)).put 4 (.ptr o.rightSrc.node)).put 8 .nil
  let t : Wide := ⟨v.reg,(s.heap.insert z.addr (siteRow (unowned z) p q)).erase o.addr⟩
  have ev : extract.exec s = some t := by
    by_cases l : o.left.node = a.pivot.node <;> by_cases r : o.right.node = a.pivot.node <;>
      simp +decide [extract,Step.seqList,Step.exec,Store.put,cur,site,field,lk,ownerRow,
        node,lo,hi,clear,mem,ne,l,r,t,v,u,target] <;>
      funext j <;> fin_cases j <;> rfl
  refine ⟨t,(Step.sound _ _ ev).1,⟨rfl,rfl,rfl,rfl⟩,rfl,?_,rfl⟩
  exact ⟨save.lo,save.hi,save.pre,save.post,save.incident,save.shortcut,save.node,save.cache,
    save.west,save.east,save.header⟩

theorem extractOwner_runs {s : Store R_front 10} (save : Saved a root (bank (wide s)))
    (cur : (wide s).reg 0 = .ptr z.addr) (site : s.heap.lookup z.addr = some (siteRow z p q))
    (own : z.owner = some o) (lk : s.heap.lookup o.addr = some (ownerRow o z.addr))
    (ne : o.addr ≠ z.addr) :
    ∃ t, extractOwner.Runs s t 21 s.size ∧ Extracted a o (wide t) ∧
      t.heap = (s.heap.insert z.addr (siteRow (unowned z) p q)).erase o.addr ∧
      Saved a root (bank (wide t)) ∧ (wide t).reg 0 = .ptr z.addr := by
  obtain ⟨u,run,out,heap,kept,pos⟩ := extract_runs save cur site own lk ne
  let ext := s.extra (R:=35) (K:=spare)
  have call := (extract.toRoutine 8).bank_runs ext run
  have e : (wide s).extend ext = s := Store.extend_base _
  rw [e] at call
  refine ⟨_,call,?_⟩
  rw [show wide (u.extend ext) = u from Store.base_extend ..]
  exact ⟨out,heap,kept,pos.trans cur⟩

end DCH.Unified.Merger.DisjointCoreFront
