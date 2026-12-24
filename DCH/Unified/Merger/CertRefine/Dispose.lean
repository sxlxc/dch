module

public import DCH.Unified.Merger.CertRefine.Indexed
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.CertRefine.Seed
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DCH.JoinDelete.Physical (Directory)
open FingerTree24 (reclaimRoot reclaimHead)
open scoped Classical

def disposePort (i : Fin 10) : Fin 32 :=
  if i = reclaimRoot then 0 else if i = reclaimHead then 24 else ⟨i.val+1,by omega⟩

def disposeBank : Fin 10 ↪ Fin 32 :=
  ⟨disposePort, show ∀ i j, disposePort i = disposePort j → i = j by decide⟩

def dropTree (side : Bool) : Code :=
  RegisterMap.program Splitter.reclaimTreeRoutine (disposeBank.trans (bank side))

theorem dropTree_runs {s : State} {side : Bool} {core g f : Rows 10} {ps : List Point} {p : ℕ}
    (a : Block s side core ps p g f) (heap : s.heap = g ∪ f) :
    ∃ t, (dropTree side).Runs s t (22*g.keys.card+11) s.size ∧ t.heap = f ∧ t.size ≤ s.size ∧
      ∀ i, (∀ j, bank side j ≠ i) → t.reg i = s.reg i := by
  obtain ⟨xs,rep,_⟩ := a
  let emb := disposeBank.trans (bank side)
  let u := RegisterMap.gather emb s
  have root : u.reg reclaimRoot = s.reg (bank side 0) := rfl
  have head : u.reg reclaimHead = Splitter.firstPtr xs := rep.left
  have shape : Splitter.OpenShape (u.reg reclaimRoot) xs p g := by rw [root];exact rep.shape
  obtain ⟨v,run,out⟩ := Splitter.reclaimTreeRoutine_runs shape head heap rep.disj
  have go := RegisterMap.runs _ emb s.reg run
  unfold u at go
  rw [RegisterMap.store_gather] at go
  refine ⟨RegisterMap.store emb s.reg v,go,out,?_,fun _ hi =>
    RegisterMap.outside emb s.reg v.reg (fun j => hi (disposeBank j))⟩
  change v.heap.keys.card ≤ s.heap.keys.card
  rw [heap,out,rows_union_card rep.disj];omega

def reclaimIndexedRoutine : Code :=
  .seq 8 (dropTree true) (.seq 8 (dropTree false) (reclaimCoreRoutine.bank 64))

theorem reclaimIndexedRoutine_runs {s : State} {d : Directory} {I : Inputs} {root : ℕ}
    {loc : LocatorTable} {core l r f : Rows 10} {p q : ℕ}
    (a : Indexed s d root I loc core l r f p q) :
    ∃ t work, reclaimIndexedRoutine.Runs s t work s.size ∧ t.heap = f ∧
      work ≤ 35*(1+(r ∪ (l ∪ core)).keys.card) := by
  obtain ⟨u,right,hu,su,save⟩ := dropTree_runs a.right a.heap
  have left := a.left.stable (t:=u) (fun i => save _ (between i))
  obtain ⟨v,drop,hv,sv,keep⟩ := dropTree_runs left hu
  have ptr : v.reg 9 = .ptr root :=
    (keep 9 (outside (by decide) false)).trans ((save 9 (outside (by decide) true)).trans a.dir)
  obtain ⟨z,k,run,hz,bound⟩ := reclaimCoreRoutine_runs (v.base (R:=16) (K:=64)) a.rep hv a.sep ptr
  have free := reclaimCoreRoutine.bank_runs (v.extra (R:=16) (K:=64)) run
  rw [Store.extend_base] at free
  have size : (v.base (R:=16) (K:=64)).size = v.size := rfl
  refine ⟨_,_,(Routine.seq_runs 8 right (Routine.seq_runs 8 drop free)).mono le_rfl
    (by omega),hz,?_⟩
  have x := a.left.disjoint
  have y := a.right.disjoint
  simp only [rows_disjoint_union_right] at x y
  rw [rows_union_card (rows_disjoint_union_right.mpr ⟨y.1,y.2.1⟩),rows_union_card x.1]
  omega

end DCH.Unified.Merger.CertRefine.Seed
