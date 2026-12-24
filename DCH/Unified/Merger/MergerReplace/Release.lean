module

public import DCH.Unified.Merger.MergerReplace.Full
public import DCH.Unified.Merger.MergerReplace.Reclaim
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.MergerReplace
open PointerMachine HeapFrame DCH.Merger DCH.Merger.Physical DCH.Unified.JoinDelete
open DCH.JoinDelete.Physical (Directory)
open CertRefine PerturbCmp Filter
open FingerTree24Mut (Step Item)
open Splitter (physSplitter firstPtr lastPtr OpenShape)
open scoped Classical

namespace Search

def detach : Step regs 10 := .seqList [
  .read 9 0 10,.read 9 1 11,.read 9 2 12,.free 9,.copy 10 9]

theorem detach_runs {s : State} {dir root : ℕ} {h : Rows 10} {xs ys : List ℕ}
    (heap : s.heap = h.insert dir (header root xs ys)) (fresh : dir ∉ h)
    (ptr : s.reg 9 = .ptr dir) :
    ∃ t, (detach.toRoutine 8).Runs s t 9 s.size ∧ t.heap = h ∧ t.reg 9 = .ptr root ∧
      t.reg 11 = front xs ∧ t.reg 12 = front ys := by
  have lk : s.heap.lookup dir = some (header root xs ys) := by rw [heap,Finmap.lookup_insert]
  have del : s.heap.erase dir = h := by
    rw [heap]
    apply Finmap.ext_lookup
    intro i
    by_cases e : i = dir
    · subst i;rw [Finmap.lookup_erase,Finmap.lookup_eq_none.mpr fresh]
    rw [Finmap.lookup_erase_ne e,Finmap.lookup_insert_of_ne _ e]
  let t : State := ⟨((((s.put 10 (.ptr root)).put 11 (front xs)).put 12 (front ys)).put
    9 (.ptr root)).reg,h⟩
  have ev : detach.exec s = some t := by
    simp +decide [detach,Step.seqList,Step.exec,ptr,lk,Finmap.mem_of_lookup_eq_some lk,
      t,Store.put,header,CertRefine.directoryRow,del]
  exact ⟨t,(Step.sound _ _ ev).1,rfl,by simp +decide [t,Store.put]⟩

private theorem total (k x l r c : ℕ) (h : k ≤ c*(1+x)) :
    9+1+(7*r+3+1+(7*l+3+1+k)) ≤ (c+1024)*(1+(r+(l+x)+1)) := by
  simp only [Nat.mul_add,Nat.add_mul,Nat.mul_one] at h ⊢
  omega

end Search

def reclaimFullRoutine : Code := .seq 8 (Search.detach.toRoutine 8)
  (.seq 8 (freeSpine 4 12 13 8) (.seq 8 (freeSpine 4 11 13 8) reclaimIndexRoutine))

theorem reclaimFullRoutine_runs (d : Directory) (dir : ℕ) (I : Inputs) (loc : LocatorTable)
    (phi : ℕ) (s : State) (owned frame : Rows 10)
    (rep : MergerRep d dir I loc phi owned)
    (heap : s.heap = owned ∪ frame) (sep : owned.Disjoint frame)
    (ptr : s.reg 9 = .ptr dir) :
    ∃ t work, reclaimFullRoutine.Runs s t work s.size ∧ t.heap = frame ∧
      work ≤ C * (1 + owned.keys.card) := by
  obtain ⟨root,x,l,r,xs,ys,b,a,c,dr,dl,n,rfl⟩ := rep.parts
  have nf : dir ∉ frame := sep _ (Finmap.mem_insert.mpr (.inl rfl))
  have df : (r ∪ (l ∪ x)).Disjoint frame := fun _ m => sep _ (Finmap.mem_insert.mpr (.inr m))
  obtain ⟨rf,lf,xf⟩ := (show r.Disjoint frame ∧ l.Disjoint frame ∧ x.Disjoint frame by
    simpa only [rows_disjoint_union_left] using df)
  rw [← rows_insert_union nf] at heap
  obtain ⟨u,go,hu,root',left,right⟩ := Search.detach_runs heap
    (fun m => (Finmap.mem_union.mp m).elim n nf) ptr
  rw [rows_union_assoc] at hu
  obtain ⟨v,one,hv,_,_,save⟩ := freeSpine_runs 4 12 13 8 (by decide) (by decide) (by decide)
    hu (rows_disjoint_union_right.mpr ⟨dr,rf⟩) c.keys c.nd (by rw [right];exact c.path.spine)
  rw [rows_union_assoc] at hv
  obtain ⟨w,two,hw,_,_,keep⟩ := freeSpine_runs 4 11 13 8 (by decide) (by decide) (by decide)
    hv (rows_disjoint_union_right.mpr ⟨dl,lf⟩) a.keys a.nd
      (by rw [save 11 (by decide) (by decide) (by decide),left];exact a.path.spine)
  obtain ⟨t,k,run,out,cost⟩ := reclaimIndexRoutine_runs d root I loc phi w x frame b hw xf
    (by rw [keep 9 (by decide) (by decide) (by decide),save 9 (by decide) (by decide) (by decide),root'])
  have su := go.output_size
  have sv := one.output_size
  have sw := two.output_size
  refine ⟨t,_,(Routine.seq_runs 8 go (Routine.seq_runs 8 one (Routine.seq_runs 8 two run))).mono
    le_rfl (by omega),out,?_⟩
  rw [keys_insert_card_of_notMem _ (fun m => n (Finmap.mem_keys.mp m)),rows_union_card dr,
    rows_union_card dl,c.keys,a.keys,List.toFinset_card_of_nodup c.nd,List.toFinset_card_of_nodup a.nd]
  exact Search.total _ _ _ _ _ cost

end DCH.Unified.Merger.MergerReplace
