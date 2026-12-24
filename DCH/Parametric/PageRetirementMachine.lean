module

public import DCH.Parametric.PagePublicationMachine
import Mathlib.Tactic

/-! Exclusive reclamation during a page transaction. Superseded
descriptors and their query records are freed through an input receipt
list. The stable resident header, sibling subtrees, and edit focus live
in the protected heap. The publication then allocates its replacement path. -/

@[expose] public section
noncomputable section
namespace DCH.IntervalTree.Sentinels.Symbolic.RecordKeys.PageRetirementMachine
open PointerMachine BTree.Addressed.DirectoryMachine PageEditMachine Merger.Physical.BridgeCode
open FingerTree.ReadCode.Block (Heap)
open FingerTree.Code.Flow
open scoped Classical

abbrev Mem := PointerMachine.Store (21+7) 4
abbrev Code := Script (21+7) 4

def receipt (desc : ℕ) (tail : Word) := row (.ptr desc) tail .nil .nil

/-- Each receipt owns itself, the superseded page descriptor, and the
route record named by that descriptor. The terminal heap is precisely
the complement of these old records. -/
inductive Owned (remaining : Heap 4) : Heap 4 → Word → ℕ → Prop
  | nil : Owned remaining remaining .nil 0
  | cons {h f d r descriptor tail n} (read : h.lookup f=some (receipt d tail))
      (desc : h.lookup d=some descriptor) (link : descriptor 2=.ptr r) (live : r∈h.keys)
      (different : f≠d ∧ f≠r ∧ d≠r)
      (next : Owned remaining (((h.erase f).erase d).erase r) tail n) :
      Owned remaining h (.ptr f) (n+1)

private theorem card_erase (h : Heap 4) (i : ℕ) (live : i∈h.keys) :
    (h.erase i).keys.card+1=h.keys.card := by
  rw [Finmap.keys_erase,Finset.card_erase_add_one live]

theorem Owned.card {remaining h w n} (owned : Owned remaining h w n) :
    h.keys.card=remaining.keys.card+3*n := by
  induction owned with
  | nil => simp
  | @cons h f d r _ _ n read desc _ live ne _ ih =>
    have fd : d∈h.keys := Finmap.mem_of_lookup_eq_some desc
    have f_ := card_erase h f (Finmap.mem_of_lookup_eq_some read)
    have d_ := card_erase (h.erase f) d (by simp [Finmap.keys_erase,ne.1.symm,fd])
    have r_ := card_erase ((h.erase f).erase d) r (by simp [Finmap.keys_erase,ne.2.1.symm,ne.2.2.symm,live])
    omega

def release (reg : Fin 28) : Routine (21+7) 4 := ⟨2,0,fun l => if l=0 then .release reg 1 else .halt⟩

private theorem release_runs (s : Mem) (reg : Fin 28) {a : ℕ} (ptr : s.reg reg=.ptr a) (live : a∈s.heap.keys) :
    (release reg).Runs s {s with heap:=s.heap.erase a} 1 s.size := by
  have step : (release reg).machine.step ((release reg).state (release reg).first s)=
      some ((release reg).state (1 : Fin 2) {s with heap:=s.heap.erase a}) := by
    simp [release,Routine.machine,Routine.state,PointerMachine.step,ptr,Finmap.mem_keys.mp live]
  refine ⟨(1 : Fin 2),rfl,(Trace.step step (.refl _)).weaken le_rfl ?_⟩
  change max s.heap.keys.card (s.heap.erase a).keys.card ≤ s.heap.keys.card
  rw [Finmap.keys_erase];simp [Finset.card_erase_le]

def loadReceipt : Code := ops [.read 21 0 24,.read 24 2 25,.read 21 1 26]
def test : Code := .branch (.equal 21 22) (set 23 1) (assign (.clear 23))
def flagWord (w : Word) : Word := if w=.nil then .scalar 1 else .nil
def advance : Code := .seq (assign (.copy 26 21)) test
def body : Routine (21+7) 4 := .seq 0 (loadReceipt.code 0) (.seq 0 (release 21)
  (.seq 0 (release 24) (.seq 0 (release 25) (advance.code 0))))
def loop : Routine (21+7) 4 := .repeatWhile (.equal 23 22) 0 body
def collect : Routine (21+7) 4 := .seq 0 ((Script.seq (assign (.clear 22)) test).code 0) loop

private theorem test_exec (s : Mem) (z : s.reg 22=.nil) :
    test.exec s=some (s.put 23 (flagWord (s.reg 21))) := by
  by_cases done_ : s.reg 21=.nil <;> simp [test,Script.exec,Comparison.target,Merger.Physical.BridgeCode.set,
    assign,Atom.exec,Assignment.eval,flagWord,done_,z]

private theorem loop_runs (remaining : Heap 4) (s : Mem) {w n} (old : Owned remaining s.heap w n)
    (head : s.reg 21=w) (z : s.reg 22=.nil) (flag : s.reg 23=flagWord w) :
    ∃ u,loop.Runs s u (19*n+1) s.size ∧ u.heap=remaining ∧ u.base.reg=s.base.reg := by
  induction n generalizing s w with
  | zero =>
    cases old
    have no : (Comparison.equal 23 22).target s=some false := by simp [Comparison.target,z,flag,flagWord]
    exact ⟨s,(Routine.while_done (body:=body) (reg:=0) no),rfl,rfl⟩
  | succ n ih =>
    cases old with | @cons _ f d r descriptor tail _ rd desc link live ne rest =>
      let m := ((s.put 24 (.ptr d)).put 25 (.ptr r)).put 26 tail
      have read : loadReceipt.exec s=some m := by
        simp [loadReceipt,ops,Script.exec,Atom.exec,Store.put,Function.update,head,rd,desc,link,receipt,row,m]
      let a : Mem := {m with heap:=m.heap.erase f}
      let b : Mem := {a with heap:=a.heap.erase d}
      let c : Mem := {b with heap:=b.heap.erase r}
      let t := c.put 21 tail
      let v := t.put 23 (flagWord tail)
      have fd : d∈s.heap.keys := Finmap.mem_of_lookup_eq_some desc
      have fLive := Finmap.mem_of_lookup_eq_some rd
      have dLive : d∈a.heap.keys := by change d∈(s.heap.erase f).keys;simp [Finmap.keys_erase,ne.1.symm,fd]
      have rLive : r∈b.heap.keys := by
        change r∈((s.heap.erase f).erase d).keys;simp [Finmap.keys_erase,ne.2.1.symm,ne.2.2.symm,live]
      have freed₁ := release_runs m 21 head fLive
      have freed₂ := release_runs a 24 rfl dLive
      have freed₃ := release_runs b 25 rfl rLive
      have cp : (assign (.copy 26 21) : Code).exec c=some t := rfl
      have last : advance.exec c=some v := by
        simp [advance,Script.exec,cp,test_exec t z,v,show t.reg 21=tail from rfl]
      have active : (Comparison.equal 23 22).target s=some true := by simp [Comparison.target,flag,z,flagWord]
      have walk := Routine.seq_runs 0 (loadReceipt.sound 0 read).1 (Routine.seq_runs 0 freed₁
        (Routine.seq_runs 0 freed₂ (Routine.seq_runs 0 freed₃ (advance.sound 0 last).1)))
      obtain ⟨u,tailRun,heap,same⟩ := ih v rest rfl z rfl
      have run := Routine.while_step active walk tailRun
      have sa : a.size+1=s.size := card_erase s.heap f fLive
      have sb : b.size+1=a.size := card_erase a.heap d dLive
      have sc : c.size+1=b.size := card_erase b.heap r rLive
      have sv : v.size=c.size := rfl
      refine ⟨u,run.mono ?_ ?_,heap,same.trans ?_⟩
      · change (6+1+(1+1+(1+1+(1+1+4))))+2+(19*n+1)≤19*(n+1)+1
        omega
      · change max (max s.size (max s.size (max s.size (max a.size (max b.size c.size))))) (max v.size v.size)≤_
        omega
      · funext j
        change v.reg (Fin.castAdd 7 j)=s.reg _
        have ne₁ : Fin.castAdd 7 j ≠ (24 : Fin 28) := by intro eq;have bad := congrArg Fin.val eq;change j.val=24 at bad;omega
        have ne₂ : Fin.castAdd 7 j ≠ (25 : Fin 28) := by intro eq;have bad := congrArg Fin.val eq;change j.val=25 at bad;omega
        have ne₃ : Fin.castAdd 7 j ≠ (26 : Fin 28) := by intro eq;have bad := congrArg Fin.val eq;change j.val=26 at bad;omega
        have ne₄ : Fin.castAdd 7 j ≠ (21 : Fin 28) := by intro eq;have bad := congrArg Fin.val eq;change j.val=21 at bad;omega
        have ne₅ : Fin.castAdd 7 j ≠ (23 : Fin 28) := by intro eq;have bad := congrArg Fin.val eq;change j.val=23 at bad;omega
        simp [v,t,c,b,a,m,Store.put,Function.update_of_ne,ne₁,ne₂,ne₃,ne₄,ne₅]

theorem collect_runs (remaining : Heap 4) (s : Mem) {w n} (old : Owned remaining s.heap w n)
    (head : s.reg 21=w) :
    ∃ u,collect.Runs s u (19*n+6) s.size ∧ u.heap=remaining ∧ u.base.reg=s.base.reg := by
  let t := s.put 22 .nil
  let m := t.put 23 (flagWord w)
  have mark : test.exec t=some m := by simpa only [show t.reg 21=w from head] using test_exec t rfl
  have cl : (assign (.clear 22) : Code).exec s=some t := rfl
  have init : (Script.seq (assign (.clear 22)) test).exec s=some m := by simp [Script.exec,cl,mark]
  obtain ⟨u,run,out,regs⟩ := loop_runs remaining m old head rfl rfl
  refine ⟨u,(Routine.seq_runs 0 ((Script.seq (assign (.clear 22)) test).sound 0 init).1 run).mono
    (by change 4+1+(19*n+1)≤_;omega) (by change max s.size s.size≤_;simp),out,regs.trans ?_⟩
  funext j
  have z : Fin.castAdd 7 j ≠ (22 : Fin 28) := by intro eq;have bad := congrArg Fin.val eq;change j.val=22 at bad;omega
  have f : Fin.castAdd 7 j ≠ (23 : Fin 28) := by intro eq;have bad := congrArg Fin.val eq;change j.val=23 at bad;omega
  simp [Store.base,m,t,Store.put,Function.update_of_ne,z,f]

def update : Routine (21+7) 4 := .seq 0 collect (PagePublicationMachine.edit.bank 7)

/-- In the same transaction the old exclusive path is retired and the
replacement installed. Each new descriptor/route pair consumes exactly
the two permanent slots retired for that level, including the leaf.
Receipt storage is released. Peak occupancy is the initial occupancy. -/
theorem update_runs {α : Type} (addr : α → ℕ) (remaining : Heap 4) (s : Mem) (g : ℕ)
    (st : RecordKeys.Store α) (focus : RecordKeys.Page.Focus α) (e : RecordKeys.Item α)
    {history w lo hi a hdr} (owned : Owned remaining s.heap history (focus.path.length+1))
    (receiptPtr : s.reg 21=history)
    (old : remaining.lookup a=some hdr) (typed : PagePublicationMachine.Header hdr) (dest : s.reg 20=.ptr a)
    (lk : remaining.lookup lo=some (keyRow (QueryPageMachine.endpoint e.lo)))
    (rk : remaining.lookup hi=some (keyRow (QueryPageMachine.endpoint e.hi)))
    (low : s.reg 2=.ptr lo) (high : s.reg 3=.ptr hi) (child : s.reg 4=.ptr (addr e.data))
    (frames : Frames addr remaining w focus.path) (cursor : s.reg 16=w) :
    ∃ u p, update.Runs s u (139*focus.path.length+63) s.size ∧
      (st.repair g focus (.one e)).ret=.one ⟨st.arity,p⟩ ∧ u.reg 0=.ptr a ∧
      PagePublicationMachine.Published addr remaining u.heap a hdr p ∧ u.size+(focus.path.length+1)=s.size := by
  obtain ⟨v,reclaimed,vh,vr⟩ := collect_runs remaining s owned receiptPtr
  have pass (j : Fin 21) : v.base.reg j=s.base.reg j := congrFun vr j
  obtain ⟨u,p,run,exact_,root,rep,sz⟩ := PagePublicationMachine.edit_runs addr v.base g st focus e
    (vh ▸ old) typed ((pass 20).trans dest) (vh ▸ lk) (vh ▸ rk) ((pass 2).trans low)
    ((pass 3).trans high) ((pass 4).trans child) (vh ▸ frames) ((pass 16).trans cursor)
  have write := PagePublicationMachine.edit.bank_runs v.extra run
  rw [Store.extend_base] at write
  have trace := Routine.seq_runs 0 reclaimed write
  have count : s.size=remaining.keys.card+3*(focus.path.length+1) := owned.card
  have vs : v.base.size=remaining.keys.card := congrArg (fun h => h.keys.card) vh
  exact ⟨u.extend v.extra,p,trace.mono (by omega) (by omega),exact_,root,vh ▸ rep,by change u.size+_=s.size;omega⟩

end DCH.IntervalTree.Sentinels.Symbolic.RecordKeys.PageRetirementMachine
