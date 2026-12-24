module

public import DCH.Unified.Merger.DirectLinks.Sweep
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DirectLinks
open PointerMachine HeapFrame DCH.Merger DCH.Merger.Physical DCH.Unified.JoinDelete
open DCH.JoinDelete.Physical (Directory)
open MergerReplace CertRefine PerturbCmp PhysMergerImpl
open FingerTree24Mut (Step)
open scoped Classical

namespace Hull

/-- Field 3 of the tagged cache is the saved visible successor. -/
def step : Step regs 10 := .seqList [.read 10 2 12,.read 12 3 13,
  .write 10 8 11,.write 10 9 13,.copy 10 11,.copy 13 10]
def loop := repeatWhileNeq 10 8 8 (step.toRoutine 8)

def Trail (h : Rows 10) : List ℕ → Prop
  | [] => True
  | i::is => (∃ r v j, h.lookup i = some r ∧ r 2 = .ptr j ∧ h.lookup j = some v ∧
      v 3 = Search.front is) ∧ Trail h is

structure Effect (h g : Rows 10) (w : Word) (is : List ℕ) : Prop where
  keys : g.keys = h.keys
  other : ∀ i, i ∉ is → g.lookup i = h.lookup i
  keep : ∀ i (f : Fin 10), f.val < 8 → fieldAt g i f = fieldAt h i f
  path : DLL g 8 9 w is
  safe : ∀ i ∈ is, Inside g (fieldAt g i 8) ∧ Inside g (fieldAt g i 9)

variable {h g f : Rows 10} {s : State} {is : List ℕ} {w : Word}

theorem Inside.move (a : Inside h w) (e : g.keys = h.keys) : Inside g w := by
  rwa [DirectLinks.Inside,e]

theorem Trail.move (a : Trail h is) (e : g.keys = h.keys)
    (keep : ∀ i (f : Fin 10), f.val < 8 → fieldAt g i f = fieldAt h i f) : Trail g is := by
  have read {i : ℕ} {v : Row} (l : h.lookup i = some v) :
      ∃ u, g.lookup i = some u ∧ ∀ k : Fin 10, k.val < 8 → u k = v k := by
    obtain ⟨u,m⟩ := Finmap.mem_iff.mp (show i ∈ g by
      rw [← Finmap.mem_keys,e,Finmap.mem_keys];exact Finmap.mem_of_lookup_eq_some l)
    exact ⟨u,m,fun k lt => (at_read m k).symm.trans ((keep i k lt).trans (at_read l k))⟩
  induction is with
  | nil => trivial
  | cons i is ih =>
    obtain ⟨⟨r,v,j,l,p,m,n⟩,tl⟩ := a
    obtain ⟨u,lu,x⟩ := read l
    obtain ⟨z,lz,y⟩ := read m
    exact ⟨⟨u,z,j,lu,(x 2 (by decide)).trans p,lz,(y 3 (by decide)).trans n⟩,ih tl⟩

theorem loop_runs (a : Trail h is) (nd : is.Nodup) (heap : s.heap = h ∪ f)
    (cur : s.reg 10 = Search.front is) (nil : s.reg 8 = .nil) (prev : Inside h (s.reg 11)) :
    ∃ t g, loop.Runs s t (13*is.length+1) s.size ∧ t.heap = g ∪ f ∧
      Effect h g (s.reg 11) is ∧ t.reg 0 = s.reg 0 ∧ t.reg 9 = s.reg 9 := by
  induction is generalizing s h with
  | nil =>
    exact ⟨s,h,whileNeq_done (cur.trans nil.symm),heap,
      ⟨rfl,fun _ _ => rfl,fun _ _ _ => rfl,trivial,by simp⟩,rfl,rfl⟩
  | cons i is ih =>
    obtain ⟨⟨r,v,j,l,p,m,n⟩,tl⟩ := a
    obtain ⟨out,uniq⟩ := List.nodup_cons.mp nd
    let row := Function.update (Function.update r 8 (s.reg 11)) 9 (Search.front is)
    let b := h.insert i row
    let u : State := ⟨((((s.put 12 (.ptr j)).put 13 (Search.front is)).put 11 (.ptr i)).put
      10 (Search.front is)).reg,b ∪ f⟩
    have inc : Seed.Contains h s.heap := fun _ _ rd => by
      rw [heap,Finmap.lookup_union_left (Finmap.mem_of_lookup_eq_some rd),rd]
    change s.reg 10 = .ptr i at cur
    have ev : step.exec s = some u := by
      simp +decide [step,Step.seqList,Step.exec,Store.put,u,cur,inc _ _ l,p,inc _ _ m,n,b,row]
      rw [heap,Finmap.insert_union]
    have go : (step.toRoutine 8).Runs s u 11 s.size := (Step.sound _ _ ev).1
    have mem := Finmap.mem_keys.mpr (Finmap.mem_of_lookup_eq_some l)
    have keys : b.keys = h.keys := by rw [show b.keys = insert i h.keys from keys_insert_eq ..,
      Finset.insert_eq_of_mem mem]
    have keep (j) (f : Fin 10) (lt : f.val < 8) : fieldAt b j f = fieldAt h j f := by
      by_cases e : j = i
      · subst j; simp [b,row,fieldAt,l,show f ≠ 8 by omega,show f ≠ 9 by omega]
      simp [fieldAt,b,e]
    have nxt : Inside h (Search.front is) := by
      cases is with
      | nil => exact .inl rfl
      | cons k ks =>
        obtain ⟨⟨_,_,_,rd,_⟩,_⟩ := tl
        exact .inr ⟨k,Finmap.mem_of_lookup_eq_some rd,rfl⟩
    obtain ⟨t,g,run,ht,eff,save,top⟩ := ih (s:=u) (tl.move keys keep) uniq rfl rfl
      (by simp +decide [u,Store.put,nil]) (.inr ⟨i,keys.symm ▸ mem,rfl⟩)
    have ne : s.reg 10 ≠ s.reg 8 := by simp [cur,nil]
    have x : fieldAt g i 8 = s.reg 11 := by simp [fieldAt,eff.other i out,b,row]
    have y : fieldAt g i 9 = Search.front is := by simp [fieldAt,eff.other i out,b,row]
    refine ⟨t,g,(whileNeq_step ne go run).mono (by rw [List.length_cons];omega)
      (by simpa using go.output_size),ht,⟨eff.keys.trans keys,?_,
      fun j f hf => (eff.keep j f hf).trans (keep j f hf),⟨x,y,eff.path⟩,?_⟩,save,top⟩
    · intro j m
      simp only [List.mem_cons,not_or] at m
      exact (eff.other _ m.2).trans (Finmap.lookup_insert_of_ne _ m.1)
    intro j hit
    rcases List.mem_cons.mp hit with e|e
    · subst j; rw [x,y]
      exact ⟨Inside.move prev (eff.keys.trans keys),Inside.move nxt (eff.keys.trans keys)⟩
    exact eff.safe j e

end Hull

end DCH.Unified.Merger.DirectLinks
