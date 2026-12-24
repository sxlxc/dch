module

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

namespace Paint

def row (r : Row) (w : Word) (a : Site) : Row :=
  Function.update (Function.update (Function.update r 3 w) 5 (.ptr a.node)) 6 (.ptr a.leaf)

def step : Step regs 10 := .seqList [
  .read 10 2 14,.read 10 5 15,.read 10 6 16,.write 14 3 15,.write 14 4 16,
  .write 10 3 11,.write 10 5 12,.write 10 6 13,.copy 10 11,.read 10 1 10,
  .read 12 4 12,.read 13 1 13]

def loop : Code := repeatWhileNeq 10 8 8 (step.toRoutine 8)

def Bare (h : Rows 10) (a : Site) :=
  ∃ r v, h.lookup a.addr = some r ∧ h.lookup a.cache = some v ∧ r 2 = .ptr a.cache ∧
    resetRow r (save v r) = r ∧ resetCache (save v r) = v ∧
    r 4 = .nil ∧ r 7 = .nil ∧ r 8 = .nil ∧ r 9 = .nil

def Mark (raw h : Rows 10) (a : Site) (w : Word) :=
  Recover raw h a ∧ fieldAt h a.addr 3 = w ∧ fieldAt h a.addr 4 = .nil ∧
  fieldAt h a.addr 5 = .ptr a.node ∧ fieldAt h a.addr 6 = .ptr a.leaf ∧
  fieldAt h a.addr 7 = .nil ∧ fieldAt h a.addr 8 = .nil ∧ fieldAt h a.addr 9 = .nil

def Marks (raw h : Rows 10) : Word → List Site → Prop
  | _, [] => True
  | w, a::xs => Mark raw h a w ∧ Marks raw h (.ptr a.addr) xs

def start (f : Site → ℕ) (last : Word) : List Site → Word
  | [] => last
  | a::_ => .ptr (f a)

def Stream (h : Rows 10) (endNode : Word) : List Site → Prop
  | [] => True
  | a::xs => Bare h a ∧ fieldAt h a.addr 1 = front xs ∧
      (∃ r, h.lookup a.node = some r ∧ r 4 = start Site.node endNode xs) ∧
      (∃ v, h.lookup a.leaf = some v ∧ v 1 = start Site.leaf .nil xs) ∧ Stream h endNode xs

def Stay (s t : State) := ∀ i : Fin regs, i.val < 10 ∨ 17 ≤ i.val → t.reg i = s.reg i

variable {s : State} {raw h f : Rows 10} {a : Site} {xs : List Site} {w z : Word}

theorem step_runs (b : Bare raw a) (heap : s.heap = h ∪ f)
    (l : h.lookup a.addr = raw.lookup a.addr) (m : h.lookup a.cache = raw.lookup a.cache)
    (node : ∃ r, h.lookup a.node = some r ∧ r 4 = w)
    (leaf : ∃ v, h.lookup a.leaf = some v ∧ v 1 = z)
    (ac : a.addr ≠ a.cache) (na : a.node ≠ a.addr) (nc : a.node ≠ a.cache)
    (la : a.leaf ≠ a.addr) (lc : a.leaf ≠ a.cache)
    (cur : s.reg 10 = .ptr a.addr) (p : s.reg 12 = .ptr a.node) (q : s.reg 13 = .ptr a.leaf) :
    ∃ t g, (step.toRoutine 8).Runs s t 23 s.size ∧ t.heap = g ∪ f ∧
      t.reg 10 = fieldAt raw a.addr 1 ∧ t.reg 11 = .ptr a.addr ∧
      t.reg 12 = w ∧ t.reg 13 = z ∧ Stay s t ∧
      Mark raw g a (s.reg 11) ∧ g.keys = h.keys ∧
      ∀ i, i ≠ a.addr → i ≠ a.cache → g.lookup i = h.lookup i := by
  obtain ⟨r,v,lr,lv,c,x,y,u,k,d,e⟩ := b
  obtain ⟨rn,n,nx⟩ := node
  obtain ⟨rl,j,jx⟩ := leaf
  have inc : Seed.Contains h s.heap := fun _ _ rd => by
    rw [heap,Finmap.lookup_union_left (Finmap.mem_of_lookup_eq_some rd),rd]
  let g := (h.insert a.cache (save v r)).insert a.addr (row r (s.reg 11) a)
  let t : State := ⟨(((((((s.put 14 (.ptr a.cache)).put 15 (r 5)).put 16 (r 6)).put
    11 (.ptr a.addr)).put 10 (r 1)).put 12 w).put 13 z).reg,g ∪ f⟩
  have ev : step.exec s = some t := by
    simp +decide [step,Step.seqList,Step.exec,Store.put,t,cur,p,q,inc _ _ (l.trans lr),c,
      inc _ _ (m.trans lv),ac,na,nc,la,lc,inc _ _ n,inc _ _ j,nx,jx,g,row,save]
    rw [heap,Finmap.insert_union,Finmap.insert_union]
  refine ⟨t,g,(Step.sound _ _ ev).1,rfl,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [at_read lr];rfl
  · rfl
  · rfl
  · rfl
  · intro i hi
    unfold regs at *
    simp [t,Store.put,show i ≠ 10 by omega,show i ≠ 11 by omega,show i ≠ 12 by omega,
      show i ≠ 13 by omega,show i ≠ 14 by omega,show i ≠ 15 by omega,show i ≠ 16 by omega]
  · have back : resetRow (row r (s.reg 11) a) (save v r) = r := by
      refine Eq.trans ?_ x
      funext i;fin_cases i <;> rfl
    refine ⟨⟨_,_,Finmap.lookup_insert _,(Finmap.lookup_insert_of_ne _ ac.symm).trans
      (Finmap.lookup_insert _),c,by rw [back,lr],by rw [y,lv]⟩,?_⟩
    simp +decide [fieldAt,g,row,u,k,d,e]
  · simp only [g,keys_insert_eq,Finset.insert_eq_of_mem
      (Finmap.mem_keys.mpr (Finmap.mem_of_lookup_eq_some (l.trans lr))),
      Finset.insert_eq_of_mem (Finmap.mem_keys.mpr (Finmap.mem_of_lookup_eq_some (m.trans lv)))]
  exact fun _ i j => (Finmap.lookup_insert_of_ne _ i).trans (Finmap.lookup_insert_of_ne _ j)

end Paint

end DCH.Unified.Merger.DirectLinks
