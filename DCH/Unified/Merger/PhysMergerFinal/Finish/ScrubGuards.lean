module
public import DCH.Unified.Merger.PhysMergerFinal.BackChain.PrepFrame
import Mathlib.Tactic

/-! Retired shortcuts still carry their guard-cache links. Erase these
two fields before handing the cells to the back-end destructor. The walk
stops at the saved successor and does not touch any surviving row. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Finish
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreBack DisjointCoreCreate MergerBands SymbolicCreate
open TieBookWrapper (Heap Row Mem Micro Code Split)
open FingerTree24Mut (Step)
open scoped Classical
open RenewPrep BackChain
variable {s t : Mem} {h f g : Heap} {cs kept : List Cut} {e : Slab.Hook}
  {pre post : Option ℕ} {vs : List Loc} {w : Renew.Window} {j : Fin 10} {high : Bool}

namespace Retiring

def clear (r : Row) : Row := Function.update (Function.update r 8 .nil) 9 .nil
def erase (h : Heap) (i : ℕ) : Heap := updField (updField h (some i) 8 .nil) (some i) 9 .nil
def walkStep : Micro := .seqList [.write 0 8 8,.write 0 9 8,.read 0 2 0]
def walk : Code := repeatWhileNeq 0 10 8 (walkStep.toRoutine 8)

def Slice (h : Heap) (post : Option ℕ) (pre : Option ℕ) : List Cut → Prop
  | [] => True
  | c::cs =>
    (∃ r, h.lookup c.addr = some r ∧
      clear r = cutRow c (optPtr pre) (cutStart cs post)) ∧
    Word.ptr c.addr ≠ optPtr post ∧ Slice h post (some c.addr) cs

theorem Slice.move (a : Slice h post pre cs)
    (keep : ∀ i ∈ cs.map Cut.addr, g.lookup i = h.lookup i) :
    Slice g post pre cs := by
  induction cs generalizing pre with
  | nil => trivial
  | cons c cs ih =>
    obtain ⟨⟨_,rd,eq⟩,off,tail⟩ := a
    exact ⟨⟨_,(keep _ List.mem_cons_self).trans rd,eq⟩,off,
      ih tail (fun i m => keep i (.tail _ m))⟩

theorem erase_apart {i k : ℕ} (ne : i ≠ k) : (erase h k).lookup i = h.lookup i := by
  have off : some k ≠ some i := fun e => ne (Option.some.inj e.symm)
  rw [erase,updField_lookup_ne _ _ off,updField_lookup_ne _ _ off]

theorem erase_read {i : ℕ} {r : Row} (rd : h.lookup i = some r) :
    (erase h i).lookup i = some (clear r) :=
  updField_lookup_self _ _ (updField_lookup_self _ _ rd)

theorem erase_runs {i : ℕ} {r : Row} (rd : s.heap.lookup i = some r)
    (cur : s.reg 0 = .ptr i) (nil : s.reg 8 = .nil) :
    (walkStep.toRoutine 8).Runs s ⟨(s.put 0 (r 2)).reg,erase s.heap i⟩ 5 s.size := by
  have ev : walkStep.exec s = some ⟨(s.put 0 (r 2)).reg,erase s.heap i⟩ := by
    simp +decide [walkStep,Step.seqList,Step.exec,cur,nil,rd,erase,updField,Store.put]
  exact (Step.sound _ _ ev).1

theorem walk_runs (a : Slice h post pre cs) (split : Split s.heap h f)
    (nd : (cs.map Cut.addr).Nodup)
    (cur : s.reg 0 = cutStart cs post) (stop : s.reg 10 = optPtr post)
    (nil : s.reg 8 = .nil) :
    ∃ t g, walk.Runs s t (7*cs.length+1) s.size ∧ Split t.heap g f ∧
      g.keys = h.keys ∧ CutSlice g post pre cs ∧
      (∀ i ∉ cs.map Cut.addr, g.lookup i = h.lookup i) ∧
      (∀ i : Fin 16, i ≠ 0 → t.reg i = s.reg i) ∧ t.reg 0 = optPtr post := by
  induction cs generalizing s h pre with
  | nil => exact ⟨s,h,whileNeq_done (cur.trans stop.symm),split,rfl,trivial,
      fun _ _ => rfl,fun _ _ => rfl,cur⟩
  | cons c cs ih =>
    obtain ⟨⟨r,rd,eq⟩,off,tail⟩ := a
    obtain ⟨sep,nd⟩ := List.nodup_cons.mp nd
    change s.reg 0 = .ptr c.addr at cur
    have go := erase_runs (split.read rd) cur nil
    have mem : c.addr ∈ h := Finmap.mem_of_lookup_eq_some rd
    let u : Mem := ⟨(s.put 0 (r 2)).reg,erase s.heap c.addr⟩
    have part : Split u.heap (erase h c.addr) f := by
      have m : ∀ i, some c.addr = some i → i ∈ h := by rintro _ ⟨⟩; exact mem
      exact (split.poke m 8 .nil).poke (fun i e => by
        rw [← Finmap.mem_keys,updField_keys,Finmap.mem_keys];exact m i e) 9 .nil
    have keep (i : Fin 16) (e : i ≠ 0) : u.reg i = s.reg i := by simp [u,Store.put,e]
    have next_ : u.reg 0 = cutStart cs post := by
      change r 2 = _
      exact congrFun eq 2
    obtain ⟨t,g,run,out,keys,rows,same,fixed,end_⟩ :=
      ih (s:=u) (tail.move (g:=erase h c.addr) (fun i m => erase_apart (fun e => sep (e ▸ m)))) part nd next_
        ((keep 10 (by decide)).trans stop) ((keep 8 (by decide)).trans nil)
    refine ⟨t,g,(whileNeq_step (by rwa [cur,stop]) go run).mono (by simp;omega)
      (by simp [u,Store.size,erase]),out,keys.trans (by simp [erase]),
      ⟨(same _ sep).trans ((erase_read rd).trans (congrArg some eq)),off,rows⟩,?_,
      fun i m => (fixed i m).trans (keep i m),end_⟩
    intro i m
    exact (same _ (fun n => m (.tail _ n))).trans
      (erase_apart (fun e => m (List.mem_cons.mpr (.inl e))))

end Retiring
end DCH.Unified.Merger.PhysMergerFinal.Finish
