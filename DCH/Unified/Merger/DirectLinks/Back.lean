module

public import DCH.Unified.Merger.DirectLinks.Change
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DirectLinks
open PointerMachine HeapFrame DCH.Merger DCH.Merger.Physical DCH.Unified.JoinDelete
open DCH.JoinDelete.Physical (Directory)
open MergerReplace CertRefine PerturbCmp PhysMergerImpl
open FingerTree24Mut (Step)
open scoped Classical

namespace Back
open Splice

def tick : Step regs 10 := .seqList [
  .write 10 3 11,.write 10 5 12,.copy 10 11,.read 10 1 10,.copy 12 3,.read 12 4 12]
def loop : Code := repeatWhileNeq 10 22 8 (tick.toRoutine 8)

def Wired (h : Rows 10) : Word → List Cell → List ℕ → Prop
  | _, [], [] => True
  | w, a::cs, i::is => fieldAt h a.addr 3 = w ∧ fieldAt h a.addr 5 = .ptr i ∧
      Wired h (.ptr a.addr) cs is
  | _, _, _ => False

def last (w : Word) : List ℕ → Word
  | [] => w
  | i::is => last (.ptr i) is

structure Effect (h g : Rows 10) (xs : List ℕ) : Prop where
  keys : g.keys = h.keys
  keep : ∀ i, i ∉ xs → g.lookup i = h.lookup i
  same : ∀ i r, h.lookup i = some r → ∃ v, g.lookup i = some v ∧
    ∀ j : Fin 10, j ≠ 3 → j ≠ 5 → v j = r j

def Stay (s t : State) := ∀ i : Fin regs, i ≠ 3 → i ≠ 10 → i ≠ 11 → i ≠ 12 → t.reg i = s.reg i

variable {h g k : Rows 10} {s : State} {cs : List Cell} {bs rs xs : List ℕ} {w : Word}

theorem Effect.spine (e : Effect h g xs) (sp : Spine 4 h w bs) : Spine 4 g w bs := by
  induction bs generalizing w with
  | nil => exact sp
  | cons i bs ih =>
    obtain ⟨ptr,r,l,tl⟩ := sp
    obtain ⟨v,rd,y⟩ := e.same _ _ l
    exact ⟨ptr,v,rd,by rw [y _ (by decide) (by decide)];exact ih tl⟩

theorem Effect.links (e : Effect h g xs) (src : Splice.Linked h w cs) : Splice.Linked g w cs := by
  induction cs with
  | nil => trivial
  | cons a cs ih =>
    obtain ⟨⟨r,l,base,n⟩,tl⟩ := src
    obtain ⟨v,rd,y⟩ := e.same _ _ l
    exact ⟨⟨v,rd,(y _ (by decide) (by decide)).trans base,
      (y _ (by decide) (by decide)).trans n⟩,ih tl⟩

theorem tick_runs {i j : ℕ} {r v : Row}
    (cur : s.reg 10 = .ptr i) (node : s.reg 12 = .ptr j)
    (lk : s.heap.lookup i = some r) (rd : s.heap.lookup j = some v) :
    ∃ t, (tick.toRoutine 8).Runs s t 11 s.size ∧ Effect s.heap t.heap [i] ∧
      fieldAt t.heap i 3 = s.reg 11 ∧ fieldAt t.heap i 5 = .ptr j ∧
      t.reg 10 = r 1 ∧ t.reg 11 = .ptr i ∧ t.reg 12 = v 4 ∧ t.reg 3 = .ptr j ∧ Stay s t := by
  let row := Function.update (Function.update r 3 (s.reg 11)) 5 (.ptr j)
  let t : State := ⟨((((s.put 11 (.ptr i)).put 10 (r 1)).put 3 (.ptr j)).put 12 (v 4)).reg,
    s.heap.insert i row⟩
  have ev : tick.exec s = some t := by
    by_cases e : j = i
    · subst j
      obtain rfl := Option.some.inj (lk.symm.trans rd)
      simp +decide [tick,Step.seqList,Step.exec,cur,node,lk,t,row,Store.put]
    simp +decide [tick,Step.seqList,Step.exec,cur,node,lk,rd,t,row,Store.put,e]
  refine ⟨t,(Step.sound _ _ ev).1,⟨?_,?_,?_⟩,?_,?_,rfl,rfl,rfl,rfl,?_⟩
  · exact keys_insert_eq _ _ _ |>.trans (Finset.insert_eq_of_mem (Finmap.mem_of_lookup_eq_some lk))
  · intro a m; simp [t,show a ≠ i by simpa using m]
  · intro a u k
    by_cases e : a = i
    · subst a
      obtain rfl := Option.some.inj (lk.symm.trans k)
      exact ⟨row,Finmap.lookup_insert _,fun q x y => by simp [row,x,y]⟩
    exact ⟨u,by simp [t,e,k],fun _ _ _ => rfl⟩
  · simp +decide [fieldAt,t,row]
  · simp +decide [fieldAt,t,row]
  intro a x y z u
  simp [t,Store.put,x,y,z,u]

end Back

end DCH.Unified.Merger.DirectLinks
