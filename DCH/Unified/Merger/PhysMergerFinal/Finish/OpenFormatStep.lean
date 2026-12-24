module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.OpenPair
public import DCH.Unified.Merger.PhysMergerFinal.Finish.NormalizeFeeds
import Mathlib.Tactic

/-! Reversing a stack of new wing sites sets both pairs of list links in one pass. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Finish
open PointerMachine HeapFrame DCH.Merger
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open TieBookWrapper (Heap Row Split)
open FingerTree24Mut (Step)
open TwoPhaseEngine Fusion MergerBands
open Refine (StackRows stackHead)
open DCH.Unified.JoinDelete
open scoped Classical
set_option maxRecDepth 4096
set_option maxHeartbeats 600000
namespace WingChain
abbrev Small := Store 8 10
variable {s t : Small} {f g h : Heap} {z y : SiteData} {p q r : Word}
  {xs ys zs : List SiteData}

def twist : Step 8 10 := .seqList [
  .read 0 1 2, .write 0 0 2, .write 0 1 1,
  .write 0 7 2, .write 0 8 1, .copy 0 1, .copy 2 0]

def advance (s : Small) (z : SiteData) (next : Word) : Small :=
  ⟨(((s.put 2 next).put 1 (.ptr z.addr)).put 0 next).reg,
    s.heap.insert z.addr (siteRow z next (s.reg 1) next (s.reg 1))⟩

theorem patch (z : SiteData) (a b c : Word) :
    Function.update (Function.update (Function.update (Function.update (siteRow z a b) 0 b)
      1 c) 7 b) 8 c = siteRow z b c b c := by
  funext i
  fin_cases i <;> rfl

theorem twist_runs (head : s.reg 0 = .ptr z.addr)
    (rd : s.heap.lookup z.addr = some (siteRow z p q)) :
    (twist.toRoutine 7).Runs s (advance s z q) 13 s.size := by
  have ok : twist.exec s = some (advance s z q) := by
    simp [twist,Step.seqList,Step.exec,Store.put,head,rd,
      show siteRow z p q .nil .nil .nil 1 = q from rfl,patch,advance]
  exact (Step.sound _ _ ok).1

def swivel := repeatWhileNeq 0 3 7 (twist.toRoutine 7)
def hd (zs : List SiteData) := stackHead zs .nil

def flipped (h : Heap) : Word → List SiteData → Prop
  | _, [] => True
  | p, z::zs => h.lookup z.addr = some (siteRow z (hd zs) p (hd zs) p) ∧
    flipped h (.ptr z.addr) zs

theorem swivel_runs (head : s.reg 0 = hd zs) (zero : s.reg 3 = .nil)
    (stack : StackRows s.heap zs) (nd : (zs.map SiteData.addr).Nodup) :
    ∃ t, swivel.Runs s t (15*zs.length+1) s.size ∧
      t.heap.keys = s.heap.keys ∧ (∀ i ∉ zs.map SiteData.addr, t.heap.lookup i = s.heap.lookup i) ∧
      flipped t.heap (s.reg 1) zs ∧
      t.reg 1 = (zs.getLast?.map fun z => Word.ptr z.addr).getD (s.reg 1) := by
  induction zs generalizing s with
  | nil =>
    change s.reg 0 = .nil at head
    exact ⟨s,whileNeq_done (head.trans zero.symm),rfl,fun _ _ => rfl,trivial,rfl⟩
  | cons z zs ih =>
    obtain ⟨⟨p,lk⟩,stack⟩ := stack
    obtain ⟨no,tail⟩ := List.nodup_cons.mp nd
    change s.reg 0 = .ptr z.addr at head
    let u := advance s z (hd zs)
    have same : u.heap.keys = s.heap.keys := by
      ext i
      rw [Finmap.mem_keys,Finmap.mem_keys,show u.heap = s.heap.insert _ _ from rfl,Finmap.mem_insert]
      exact or_iff_right_of_imp (fun e => e.symm ▸ Finmap.mem_of_lookup_eq_some lk)
    have off (i) (m : i ≠ z.addr) : u.heap.lookup i = s.heap.lookup i :=
      Finmap.lookup_insert_of_ne _ m

    have rest : StackRows u.heap zs := Normal.headers stack (fun w m => off _ (by
      rintro he
      exact no (List.mem_map.mpr ⟨_,m,he⟩)))
    have fresh : u.reg 1 = .ptr z.addr := by simp [u,advance,Store.put]
    obtain ⟨t,go,keys,keep,final,prev⟩ := ih (s:=u)
      (by simp [u,advance,Store.put]) (by simp [u,advance,Store.put,zero]) rest tail
    have run : (twist.toRoutine 7).Runs s u 13 s.size := twist_runs head lk
    have ne : s.reg 0 ≠ s.reg 3 := by rw [head,zero];simp
    refine ⟨t, (whileNeq_step ne run go).mono ?_ ?_,keys.trans same,?_,⟨?_,?_⟩,?_⟩
    · simp;omega
    · have sz : u.size = s.size := congrArg Finset.card same
      omega
    · intro i m
      simp only [List.map_cons,List.mem_cons,not_or] at m
      exact (keep _ m.2).trans (off _ m.1)
    · exact (keep _ no).trans (Finmap.lookup_insert _)
    · rwa [fresh] at final
    · rw [prev,fresh]
      cases zs <;> simp [List.getLast?_cons]
end WingChain
end DCH.Unified.Merger.PhysMergerFinal.Finish
