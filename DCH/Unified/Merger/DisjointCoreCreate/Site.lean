module
public import DCH.Unified.Merger.DisjointCoreCreate.TwoBounds
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreCreate
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore InitLane PerturbCmp CertRefine.PerturbBridge
open TieBookWrapper (Mem Heap Row Micro)
open MergerInit.Machine
open FingerTree24Mut (Step)
open scoped Classical

open TieBookWrapper (Split)
namespace Bridge

variable {s : Wide} {next_ : Option ℕ} {z : SiteData}

theorem prepend_heap {h k : Heap} {i : ℕ} {r : Row} (head : SiteHead h (optPtr next_))
    (read : k.lookup i = some r)
    (keep : ∀ j, j ≠ i → optPtr next_ ≠ .ptr j → k.lookup j = h.lookup j)
    (change_ : ∀ j row, optPtr next_ = .ptr j → h.lookup j = some row →
      k.lookup j = some (Function.update row 0 (.ptr i))) :
    k = (updField h next_ 0 (.ptr i)).insert i r := by
  apply Finmap.ext_lookup
  intro j
  by_cases e : j = i
  · subst j;rw [read,Finmap.lookup_insert]
  rw [Finmap.lookup_insert_of_ne _ e]
  by_cases old : next_ = some j
  · subst next_
    change SiteHead h (.ptr j) at head
    cases head with
    | cons lk => exact (change_ j _ rfl lk).trans (updField_lookup_self _ _ lk).symm
  have ne : optPtr next_ ≠ .ptr j := by cases next_ <;> simp [optPtr] at old ⊢ ; assumption
  exact (keep j e ne).trans (updField_lookup_ne _ _ old).symm

def nodeLink (h : Heap) (v : Loc) := ∃ r, h.lookup v.addr = some r ∧ r 5 = .ptr v.node

def siteArgs (side : Bool) : Step 35 10 := .seqList [
  .read 16 5 24,.read 17 5 25,.read 18 5 26,.read 21 5 27,
  .copy 0 2,.copy 23 1,.copy 22 0,.clear 3,.const (if side then 3 else 2) 4]

def vacant (lo hi : BoundRec) (side : Bool) : SiteData :=
  ⟨0,lo,hi,.nil,[],[],0,∅,none,side,true,false,false⟩

def openSite (side : Bool) : Routine 35 10 :=
  .seq 9 ((siteArgs side).toRoutine 9) (localCall prependSite)

structure Nodes (s : Wide) (p q a b : Loc) : Prop where
  regp : s.reg 16 = .ptr p.addr
  regq : s.reg 17 = .ptr q.addr
  rega : s.reg 18 = .ptr a.addr
  regb : s.reg 21 = .ptr b.addr
  lp : nodeLink s.heap p
  lq : nodeLink s.heap q
  la : nodeLink s.heap a
  lb : nodeLink s.heap b

variable {p q a b : Loc} {lo hi : BoundRec}

theorem openSite_runs (side : Bool) (data : Nodes s p q a b)
    (head : SiteHead s.heap (optPtr next_)) (cur : s.reg 22 = optPtr next_)
    (L : s.reg 23 = .ptr lo.addr) (H : s.reg 0 = .ptr hi.addr) :
    ∃ t i, let z := (vacant lo hi side).freshAt i
      (openSite side).Runs s t 36 (s.size+1) ∧ i ∉ s.heap ∧ t.reg 0 = .ptr i ∧
      t.heap = (updField s.heap next_ 0 (.ptr i)).insert i (siteRow z .nil (optPtr next_)) ∧
      t.reg 24 = .ptr p.node ∧ t.reg 25 = .ptr q.node ∧
      t.reg 26 = .ptr a.node ∧ t.reg 27 = .ptr b.node := by
  obtain ⟨P,Q,A,B,⟨_,rp,ep⟩,⟨_,rq,eq⟩,⟨_,ra,ea⟩,⟨_,rb,eb⟩⟩ := data
  let u := (((s.put 24 (.ptr p.node)).put 25 (.ptr q.node)).put 26 (.ptr a.node)).put 27 (.ptr b.node)
  let w := ((((u.put 2 (.ptr hi.addr)).put 1 (.ptr lo.addr)).put 0 (optPtr next_)).put 3 .nil).put 4
    (.scalar (if side then 3 else 2))
  have ev : (siteArgs side).exec s = some w := by
    simp +decide [siteArgs,Step.seqList,Step.exec,Store.put,w,u,P,Q,A,B,rp,ep,rq,eq,ra,ea,rb,eb,L,H,cur]
  have go : ((siteArgs side).toRoutine 9).Runs s w 17 s.size := (Step.sound _ _ ev).1
  have hh : (bottom w).reg 0 = optPtr next_ := by
    change w.reg 0 = _;simp +decide [w,Store.put]
  have flags : (bottom w).reg 4 = (vacant lo hi side).flags := by
    change w.reg 4 = _;cases side <;> norm_num [w,Store.put,vacant,SiteData.flags]
  obtain ⟨m,i,run,fr,ptr,rd,_,keep,upd⟩ := prependSite_runs (s:=bottom w) (vacant lo hi side)
    (by rw [hh];exact head) (by change w.reg 1 = _;simp +decide [w,Store.put,vacant])
    (by change w.reg 2 = _;simp +decide [w,Store.put,vacant]) rfl flags
  obtain ⟨t,call,out,save⟩ := local_runs run
  subst m
  rw [hh] at rd keep upd
  exact ⟨t,i,(Routine.seq_runs 9 go call).mono le_rfl (max_le (by omega) le_rfl),fr,ptr,
    prepend_heap head rd keep upd,save 8,save 9,save 10,save 11⟩

end Bridge

end DCH.Unified.Merger.DisjointCoreCreate
